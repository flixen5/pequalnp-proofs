import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115879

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

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def sGoal : Nat := 0xb81455
def s0Mask : Nat := 0x63
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 5, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x8180a00028180200, 4)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x820804 0x94a4b05 6 3 4 2 1 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x498a i
def s0Tags := dagTraceTags s0Mask 4 (dagTagBases s0StockWords 0xa5a5 0x9669 4) 2 s0Data
def s0States := dagTrace s0Mask s0StockWords 2 s0Data
def s0Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92838024188a6 5 i.val)
def s0Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92838024188a6 5 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x2, 4), (0x1, 6)], [(0x40, 6), (0x20, 4)])], s0Move0Map, s0Move0Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 3 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 3 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 3 s0States s0Moves s0Links 0) s0StockWords 2 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 3 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0x252
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 6, 9]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9072992310024 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0xc60
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 3, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac4a0e41a962080a6 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0xe7
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 5, 6, 7]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s3Sample : (Nat × Nat) := (0xa06008080e00008180e02028000e06028080200, 9)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa28a28a05 0x4e3d2b1a09 6 3 4 3 1 4
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1cd5a92 i
def s3Tags := dagTraceTags s3Mask 9 (dagTagBases s3StockWords 0x929212648db 0x5450c2abca1 9) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 5 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 3 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 5 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 32 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 5 s3States s3Moves s3Links 0) s3StockWords 3 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 5 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 5 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s4Mask : Nat := 0x273
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 5, 6, 9]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a907498a311020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerRelabelMasked s4Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x2d6
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 6, 7, 9]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a905498e301022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
  apply lowerRelabelMasked s5Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0xad400
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [2, 3, 5, 7, 9]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4941ab4a0e6290628cde1031ca 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerRelabelMasked s6Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0x700007
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 4, 5, 6, 7]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 1, 22, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0x8542c14008082c000b05402140b0080200, 8)
def s7Witnesses := unpackWitnesses s7StockWords []
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe38e38c46 0x242f4798b1545c0d 6 3 5 3 1 4
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x21caa71a i
def s7Tags := dagTraceTags s7Mask 8 (dagTagBases s7StockWords 0x228855cc33 0x5aa5005aa5 8) 3 s7Data
def s7States := dagTrace s7Mask s7StockWords 3 s7Data
def s7Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84409ca307b9ac5a928398a41d6d4 5 i.val)
def s7Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84409ca307b9ac5a928398a41d6d4 5 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1, 20), (0x4, 19), (0x2, 21)], [(0x100000, 20), (0x400000, 21), (0x200000, 19)])], s7Move0Map, s7Move0Inverse)]
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 25 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 5 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 3 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 5 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 32 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 5 s7States s7Moves s7Links 0) s7StockWords 3 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 5 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 5 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ s7Autos _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp [s7Cuts]
def s8Mask : Nat := 0xe0000e
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 4, 6, 7, 8]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dcd62d4941cc51882405ed5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x1300013
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 4, 5, 6, 9]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b62b49ca307b9ac5a928398a311020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerRelabelMasked s9Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1600016
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 4, 6, 7, 9]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e5183dcd62d4941cc5c56c301022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x1c0001c
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 4, 7, 8, 9]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a4e5183dcd62d4941cc5c5ec101062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x701c00
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 4, 5, 6, 7]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 4, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a941cc520c410316a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked s12Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0xd03400
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 4, 5, 7, 8]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 4, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49ca307b96941cc520c41031aa 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked s13Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0xc63
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac4a0e459823128a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x8c411
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 2, 3, 5, 9]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 4, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bba64b56928c1ac5a507314620a9e0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked s15Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x300063
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 4, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84d5b4e5183dcd62d4941c83100b4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked s16Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0x6000c6
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 4, 6, 7]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6b16a4a0a4b08e305426 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0x601806
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 4, 6, 7]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 4, s18Goal)
def s18Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6a928398a45d423032c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked s18Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s19Mask : Nat := 0x300c60
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 2, 4, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 4, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bacd5b4e5183dcd6250720c41028b4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked s19Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s20Mask : Nat := 0x6018c0
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 2, 4, 6, 7]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 4, s20Goal)
def s20Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6a92829062b30e105566 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked s20Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s21Mask : Nat := 0x2f7
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 5, 6, 7, 9]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 4, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 4 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s22Mask : Nat := 0xf0000f
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 4, 5, 6, 7, 8]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 20, 21, 23, 0, 0, 0, 0, 0, 0, 0, 1, 3, 22, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s22Sample : (Nat × Nat) := (0x2170b0540614008082c000b05c0615008502c02018000617008542c14018080200, 15)
def s22Witnesses := unpackWitnesses s22StockWords []
def s22Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1083522 0x7942ca0874039 5 2 10 2 1 3
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xca2ca10e80e4 i
def s22Tags := dagTraceTags s22Mask 15 (dagTagBases s22StockWords 0x21080842421052979ce0c63 0x89926449112000132259bb 15) 4 s22Data
def s22States := dagTrace s22Mask s22StockWords 4 s22Data
def s22MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s22Moves := dagMoves s22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Autos : DagMovesOK s22Mask s22Goal 25 s22Moves := dagMovesOfCheck (by decide +kernel)
def s22Check := dagCheckNode s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) 4 s22States s22Moves s22Links s22Sample s22Tags
def s22RootAt (token : Nat) : Bool :=
  let s := rootState s22StockWords 4 token
  !dagAllowedRoot s22Witnesses s.2.1 || dagLocal s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s ||
  dagRef 4 s22States s22Moves s22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootBlock0 : treeBlock 0 32 s22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootBlock32 : treeBlock 32 32 s22RootAt = true := by decide +kernel
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 4 s22States s22Moves s22Links 0) s22StockWords 4 = true := (@treeBlock_merge 0 32 32 s22RootAt s22RootBlock0 s22RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 4 s22Check = true := by decide +kernel
theorem s22Blocks : treeBlock 0 4 s22Check = true := s22Block0
theorem s22Known : Known s22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := by
  apply lowerDag _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s23Mask : Nat := 0x1b0001b
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 4, 5, 6, 8, 9]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16be2b49ca307b9ac5a928398a219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := by
  apply lowerRelabelMasked s23Rows s22Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s24Mask : Nat := 0x1d0001d
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 4, 5, 7, 8, 9]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 5, s24Goal)
def s24Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1520c409ca307b9ac5a928398a1c5ed4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 5 := by
  apply lowerRelabelMasked s24Rows s22Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s25Mask : Nat := 0x1e0001e
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 4, 6, 7, 8, 9]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s10Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 4, 21, 23, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 22, 24, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s25Sample : (Nat × Nat) := (0xb05c06150081030020185c02150c0102c020085c30150b01006020c05c2c15018100202, 16)
def s25Witnesses := unpackWitnesses s25StockWords []
def s25Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s25Tags := dagTraceTags s25Mask 16 (dagTagBases s25StockWords 0x2222888811114444cccc3333 0x1248481281242481936c6c93 16) 4 s25Data
def s25States := dagTrace s25Mask s25StockWords 4 s25Data
def s25MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s25Moves := dagMoves s25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves := dagMovesOfCheck (by decide +kernel)
def s25Check := dagCheckNode s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) 0 s25States s25Moves s25Links s25Sample s25Tags
def s25RootAt (token : Nat) : Bool :=
  let s := rootState s25StockWords 4 token
  !dagAllowedRoot s25Witnesses s.2.1 || dagLocal s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s ||
  dagRef 0 s25States s25Moves s25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock0 : treeBlock 0 32 s25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock32 : treeBlock 32 32 s25RootAt = true := by decide +kernel
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 0 s25States s25Moves s25Links 0) s25StockWords 4 = true := (@treeBlock_merge 0 32 32 s25RootAt s25RootBlock0 s25RootBlock32)
theorem s25Blocks : treeBlock 0 0 s25Check = true := rfl
theorem s25Known : Known s25Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := by
  apply lowerDag _ _ _ _ s25Autos _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s26Mask : Nat := 0xf03c00
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [2, 4, 5, 6, 7, 8]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b928398a4188206b16a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := by
  apply lowerRelabelMasked s26Rows s22Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s27Mask : Nat := 0x6018c6
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 4, 6, 7]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1661c58bd2728c1ee6a9282907559820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerRelabelMasked s27Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s28Mask : Nat := 0x1290252
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 3, 4, 6, 9]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
def s28Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189a497b52517b9ac5a90728c5581820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 5 := by
  apply lowerRelabelMasked s28Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s29Mask : Nat := 0x1ce7
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 5, 6, 7]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 4, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 4 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s30Mask : Nat := 0x4e73
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 5, 6, 9]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 6, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s1Fact, s2Fact]
def s30Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 6, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 9, 11, 14, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s30Sample : (Nat × Nat) := (0x48280a06008101c00028280206070101600008281c06058101200070281606048100a00058281206028100200, 20)
def s30Witnesses := unpackWitnesses s30StockWords []
def s30Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8a1142284508a1142284418630c2184308610c210c2084108208c017e2fc1f83f07c2f45e0bb1760ec1c1b806c4d458a2f2568ac13a2614a2905111f334a6087c80f 0x2e01cda051b00a351942d31c5ac50b004563142a01c54021a9881598a2a00852650a0c72f99a5b3344e060980a1280e2433446068624b0f3102231e420533d8a6b994d63284003c7d8d0f3151d328a6c5270078db1a1a32832050618a8b995163282a03a3c044a00e93011a72593d882918e933142405544078880e9001c1e010380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 11 4 12 6 1 6
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 6 17 0x1ca314378a16628880845941ec70f0606828340e1acd0c068631e2c14960789c68462a1d940c0785c6823281014098a836541b280c0e860742628082a040e820701010083e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def s30Tags := dagTraceTags s30Mask 20 (dagTagBases s30StockWords 0x222224444499999888884444433333 0x925a425a4948012136c8c813624801 20) 5 s30Data
def s30States := dagTrace s30Mask s30StockWords 5 s30Data
def s30Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac491683982a188a0 5 i.val)
def s30Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac491683982a188a0 5 i.val)
def s30MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x4041, 0), (0x2, 4), (0x10, 6), (0x200, 2)], [(0x20, 4), (0x400, 6), (0x800, 2)])], s30Move0Map, s30Move0Inverse)]
def s30Moves := dagMoves s30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Autos : DagMovesOK s30Mask s30Goal 25 s30Moves := dagMovesOfCheck (by decide +kernel)
def s30Check := dagCheckNode s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) 47 s30States s30Moves s30Links s30Sample s30Tags
def s30RootAt (token : Nat) : Bool :=
  let s := rootState s30StockWords 5 token
  !dagAllowedRoot s30Witnesses s.2.1 || dagLocal s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s ||
  dagRef 47 s30States s30Moves s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock0 : treeBlock 0 32 s30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock32 : treeBlock 32 32 s30RootAt = true := by decide +kernel
theorem s30Roots : dagCheckRoots s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 47 s30States s30Moves s30Links 0) s30StockWords 5 = true := (@treeBlock_merge 0 32 32 s30RootAt s30RootBlock0 s30RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block0 : treeBlock 0 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block16 : treeBlock 16 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block32 : treeBlock 32 15 s30Check = true := by decide +kernel
theorem s30Blocks : treeBlock 0 47 s30Check = true := (@treeBlock_merge 0 16 31 s30Check s30Block0 (@treeBlock_merge 16 16 15 s30Check s30Block16 s30Block32))
theorem s30Known : Known s30Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 6 := by
  apply lowerDag _ _ _ _ s30Autos _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · simp only [s30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s31Mask : Nat := 0x5ad6
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 6, 7, 9]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9aa5b128298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply lowerRelabelMasked s31Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s32Mask : Nat := 0x98273
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 3, 5, 6, 9]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945cd63d6a84ca83992018824 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply lowerRelabelMasked s32Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s33Mask : Nat := 0xb02d6
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 3, 6, 7, 9]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab493dcd6456a84ce82992218024 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply lowerRelabelMasked s33Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s34Mask : Nat := 0x9cc13
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 2, 3, 5, 6, 9]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s34Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 10, 19, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 14, 15, 16, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s34Sample : (Nat × Nat) := (0x704c160a0081020000584c020a080101e000084c200a078101c000804c1e0a0701016000784c1c0a058100200, 20)
def s34Witnesses := unpackWitnesses s34StockWords []
def s34Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xcc3 0x6ead2b 4 2 6 1 1 4
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x2e56 i
def s34Tags := dagTraceTags s34Mask 20 (dagTagBases s34StockWords 0xaaaaa0000055555888884444433333 0x801247ec9301248136c8c813624801 20) 4 s34Data
def s34States := dagTrace s34Mask s34StockWords 4 s34Data
def s34Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab454a2b73dac84d28398a018824 5 i.val)
def s34Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab454a2b73dac84d28398a018824 5 i.val)
def s34MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x2, 0), (0x1, 4), (0x4000, 1), (0x800, 5), (0x400, 9)], [(0x10, 4), (0x80000, 9), (0x10000, 5), (0x8000, 1)])], s34Move0Map, s34Move0Inverse)]
def s34Moves := dagMoves s34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Autos : DagMovesOK s34Mask s34Goal 25 s34Moves := dagMovesOfCheck (by decide +kernel)
def s34Check := dagCheckNode s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) 2 s34States s34Moves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34StockWords 4 token
  !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 2 s34States s34Moves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 32 s34RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock32 : treeBlock 32 32 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 2 s34States s34Moves s34Links 0) s34StockWords 4 = true := (@treeBlock_merge 0 32 32 s34RootAt s34RootBlock0 s34RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block0 : treeBlock 0 2 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 2 s34Check = true := s34Block0
theorem s34Known : Known s34Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := by
  apply lowerDag _ _ _ _ s34Autos _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s35Mask : Nat := 0xad415
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 3, 5, 7, 9]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 5, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s35Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 10, 12, 19, 0, 0, 0, 0, 0, 0, 14, 15, 17, 14, 14, 14, 14, 14, 14, 14, 14, 14], rfl⟩
def s35Sample : (Nat × Nat) := (0x784c1c0c088281e040700822000704c220c078281c04088081e000884c1e0c070282204078081c00, 18)
def s35Witnesses := unpackWitnesses s35StockWords []
def s35Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2850a14284982ad084 0x401c381c2620331e281a26281836102e0826001e 7 3 11 4 1 4
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xe4038d8f2034b14106c017004c00f0 i
def s35Tags := dagTraceTags s35Mask 18 (dagTagBases s35StockWords 0x9249124922492608206186071c7 0x4a42494a49094ad6f64a4240000 18) 4 s35Data
def s35States := dagTrace s35Mask s35StockWords 4 s35Data
def s35MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s35Moves := dagMoves s35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Autos : DagMovesOK s35Mask s35Goal 25 s35Moves := dagMovesOfCheck (by decide +kernel)
def s35Check := dagCheckNode s35Mask s35Goal s35Chart (dagKnownCloses s35Goal s35Cuts) 9 s35States s35Moves s35Links s35Sample s35Tags
def s35RootAt (token : Nat) : Bool :=
  let s := rootState s35StockWords 4 token
  !dagAllowedRoot s35Witnesses s.2.1 || dagLocal s35Mask s35Goal s35Chart (dagKnownCloses s35Goal s35Cuts) s ||
  dagRef 9 s35States s35Moves s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootBlock0 : treeBlock 0 32 s35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootBlock32 : treeBlock 32 32 s35RootAt = true := by decide +kernel
theorem s35Roots : dagCheckRoots s35Mask s35Goal s35Chart (dagKnownCloses s35Goal s35Cuts) s35Witnesses (dagRef 9 s35States s35Moves s35Links 0) s35StockWords 4 = true := (@treeBlock_merge 0 32 32 s35RootAt s35RootBlock0 s35RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Block0 : treeBlock 0 9 s35Check = true := by decide +kernel
theorem s35Blocks : treeBlock 0 9 s35Check = true := s35Block0
theorem s35Known : Known s35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 5 := by
  apply lowerDag _ _ _ _ s35Autos _ _ _ s35Known _ s35Roots s35Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [s35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s36Mask : Nat := 0x7000e7
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 4, 5, 6, 7]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 6, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s7Fact, s16Fact, s17Fact]
def s36Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 20, 21, 0, 0, 0, 0, 0, 0, 0, 1, 5, 7, 22, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s36Sample : (Nat × Nat) := (0xb0540e140281802020b0000e150285002060b0080e000285402140b0180e020280002150b0500e06028080200, 20)
def s36Witnesses := unpackWitnesses s36StockWords []
def s36Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2c0b02c0b02c0b02c0b02b1a86a0a4681a02809c6709c2709c261982428c61278db360d715856058142501223cc0f 0xc6041181c478a1162043880f81040c50f81eaac70f3343aca0e33436ca2d01c358a0cb34300d0bb28acc78b0292b8a0a31c26ca0902822ca8801d1eca8701d1a070603e160f4503b120de2036800d440330e0bc302e0a0b4202b0607c101e02074001b 10 4 11 6 1 6
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc519c418c415628e03ce668c650c668b650bc50a668a068a65090529c508638765040504654203a2654103a1038107c007a0076006e0066005e005c005a0056003e003c003a00360 i
def s36Tags := dagTraceTags s36Mask 20 (dagTagBases s36StockWords 0x10842a52944a529c63182108418c63 0xccccc1111122222888886666611111 20) 5 s36Data
def s36States := dagTrace s36Mask s36StockWords 5 s36Data
def s36Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b94149ca307b9ac5a92838ac419835 5 i.val)
def s36Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b94149ca307b9ac5a92838ac419835 5 i.val)
def s36MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x100082, 0), (0x4, 4), (0x1, 21), (0x20, 17)], [(0x200000, 21), (0x40, 4), (0x400000, 17)])], s36Move0Map, s36Move0Inverse)]
def s36Moves := dagMoves s36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Autos : DagMovesOK s36Mask s36Goal 25 s36Moves := dagMovesOfCheck (by decide +kernel)
def s36Check := dagCheckNode s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) 36 s36States s36Moves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36StockWords 5 token
  !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 36 s36States s36Moves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 32 s36RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock32 : treeBlock 32 32 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 36 s36States s36Moves s36Links 0) s36StockWords 5 = true := (@treeBlock_merge 0 32 32 s36RootAt s36RootBlock0 s36RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block0 : treeBlock 0 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block16 : treeBlock 16 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block32 : treeBlock 32 4 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 36 s36Check = true := (@treeBlock_merge 0 16 20 s36Check s36Block0 (@treeBlock_merge 16 16 4 s36Check s36Block16 s36Block32))
theorem s36Known : Known s36Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s16Stock) s7Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 6 := by
  apply lowerDag _ _ _ _ s36Autos _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s37Mask : Nat := 0xd001ad
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 4, 5, 7, 8]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 5, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace51bc1e81d9cd3898b524d4204a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 5 := by
  apply lowerRelabelMasked s37Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s38Mask : Nat := 0xe001ce
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 4, 6, 7, 8]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 6, s38Goal)
def s38Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dcd6216a3986928837202d5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 6 := by
  apply lowerRelabelMasked s38Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s39Mask : Nat := 0x1300273
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 4, 5, 6, 9]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b62b49ca307b9ac5a907498a311020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply lowerRelabelMasked s39Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s40Mask : Nat := 0x1900339
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 4, 5, 8, 9]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 5, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16ace51241e9c0dcd45d8b51cc0104b4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 5 := by
  apply lowerRelabelMasked s40Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s41Mask : Nat := 0x1a0035a
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 4, 6, 8, 9]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 6, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a4e5183dcd6216a498672903710315 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 6 := by
  apply lowerRelabelMasked s41Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s42Mask : Nat := 0x701c07
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 2, 4, 5, 6, 7]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 5, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bce51ac16f0d9cc68928398b422860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 5 := by
  apply lowerRelabelMasked s42Rows s35Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s43Mask : Nat := 0xd0340d
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 4, 5, 7, 8]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 5, s43Goal)
def s43Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace51bc1af1d9cc58928398b422820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 5 := by
  apply lowerRelabelMasked s43Rows s35Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s44Mask : Nat := 0x1605816
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 2, 4, 6, 7, 9]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 6, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e5183daa4b9075b3062d6c418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 6 := by
  apply lowerRelabelMasked s44Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s45Mask : Nat := 0x1c0701c
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 2, 4, 7, 8, 9]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 6, s45Goal)
def s45Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a4e5183d6a4b9076b3062dec408062 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 6 := by
  apply lowerRelabelMasked s45Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s46Mask : Nat := 0x701ce0
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [1, 2, 4, 5, 6, 7]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 6, s46Goal)
def s46Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9a941062398a10316a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 6 := by
  apply lowerRelabelMasked s46Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s47Mask : Nat := 0xd035a0
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [1, 2, 4, 5, 7, 8]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 5, s47Goal)
def s47Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ace51bc1e86d9cb3b12620c54080aa 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 5 := by
  apply lowerRelabelMasked s47Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s48Mask : Nat := 0xe039c0
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 2, 4, 6, 7, 8]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 6, s48Goal)
def s48Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dca4a0a4399a313177082d5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 6 := by
  apply lowerRelabelMasked s48Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s49Mask : Nat := 0x1304e60
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [1, 2, 4, 5, 6, 9]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4e51541ee595ac4990720c5408315 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 5 := by
  apply lowerRelabelMasked s49Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s50Mask : Nat := 0x16b0016
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 3, 4, 6, 7, 9]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 6, s50Goal)
def s50Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a49ee6b16a4c50784ec62d70218024 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply lowerRelabelMasked s50Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s51Mask : Nat := 0x19c8019
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 3, 4, 5, 8, 9]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 6, s51Goal)
def s51Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a8c808c1cd62d4941cc594de20df14 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 6 := by
  apply lowerRelabelMasked s51Rows s36Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s52Mask : Nat := 0x1398260
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [1, 3, 4, 5, 6, 9]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 6, s52Goal)
def s52Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2e6b16a414e4499e314e1408315 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 6 := by
  apply lowerRelabelMasked s52Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s53Mask : Nat := 0x1ad0340
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [1, 3, 4, 6, 8, 9]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 6, s53Goal)
def s53Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a45ee6b16a3a0a449a4314e1708315 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 6 := by
  apply lowerRelabelMasked s53Rows s30Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s54Mask : Nat := 0x3ff
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 5, 6, 7, 8, 9]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 5, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s54Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 6, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 7, 8, 9, 1, 1, 1, 1, 1, 1], rfl⟩
def s54Sample : (Nat × Nat) := (0x28180604008081200018180204048081000008181204040080e00048181004038080a00040180e04028080600038180a04018080200, 24)
def s54Witnesses := unpackWitnesses s54StockWords []
def s54Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s54Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s54Tags := dagTraceTags s54Mask 24 (dagTagBases s54StockWords 0x444444000000222222888888111111888888777777 0x124800492492001248248001800124937fec6c8013 24) 4 s54Data
def s54States := dagTrace s54Mask s54StockWords 4 s54Data
def s54MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s54Moves := dagMoves s54MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Autos : DagMovesOK s54Mask s54Goal 25 s54Moves := dagMovesOfCheck (by decide +kernel)
def s54Check := dagCheckNode s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) 0 s54States s54Moves s54Links s54Sample s54Tags
def s54RootAt (token : Nat) : Bool :=
  let s := rootState s54StockWords 4 token
  !dagAllowedRoot s54Witnesses s.2.1 || dagLocal s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) s ||
  dagRef 0 s54States s54Moves s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock0 : treeBlock 0 32 s54RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock32 : treeBlock 32 32 s54RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock64 : treeBlock 64 32 s54RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock96 : treeBlock 96 32 s54RootAt = true := by decide +kernel
theorem s54Roots : dagCheckRoots s54Mask s54Goal s54Chart (dagKnownCloses s54Goal s54Cuts) s54Witnesses (dagRef 0 s54States s54Moves s54Links 0) s54StockWords 4 = true := (@treeBlock_merge 0 64 64 s54RootAt (@treeBlock_merge 0 32 32 s54RootAt s54RootBlock0 s54RootBlock32) (@treeBlock_merge 64 32 32 s54RootAt s54RootBlock64 s54RootBlock96))
theorem s54Blocks : treeBlock 0 0 s54Check = true := rfl
theorem s54Known : Known s54Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 5 := by
  apply lowerDag _ _ _ _ s54Autos _ _ _ s54Known _ s54Roots s54Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s54StockWords; decide +kernel
  · decide +kernel
  · simp only [s54Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s55Mask : Nat := 0x1f07c00
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [2, 4, 5, 6, 7, 8, 9]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 5, s55Goal)
def s55Witnesses := unpackWitnesses s55StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 5 := by
  apply essentialLift (witnesses := s55Witnesses) (cut := s26Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s26StockWords) (by decide +kernel)
  · exact s26Stock
  · decide +kernel
def s56Mask : Nat := 0x1ff8000
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [3, 4, 5, 6, 7, 8, 9]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 5, s56Goal)
def s56Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6b16a4a0e6290620825184df7b5714 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 5 := by
  apply lowerRelabelMasked s56Rows s54Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s57Mask : Nat := 0x3def
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 1, 2, 5, 6, 7, 8]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 5, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := [s29Fact]
def s57Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 10, 12, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 7, 8, 11, 13, 1, 1, 1, 1, 1], rfl⟩
def s57Sample : (Nat × Nat) := (0xe0c028280606008081a0002830060a008181a0205800060c008281a06058081000008301a0a058181002038001a0c058281006038080a0005830100a038180a0201800100c038280a06018080200, 35)
def s57Witnesses := unpackWitnesses s57StockWords []
def s57Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x119 0x72803a 3 1 10 1 1 3
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0x328874 i
def s57Tags := dagTraceTags s57Mask 35 (dagTagBases s57StockWords 0x25294a5291084210844a5294a538c6318c60842108420c6318c63 0x5555544ca0000444408aaa22014400008881199988031008ceee199880023 35) 4 s57Data
def s57States := dagTrace s57Mask s57StockWords 4 s57Data
def s57MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s57Moves := dagMoves s57MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Autos : DagMovesOK s57Mask s57Goal 25 s57Moves := dagMovesOfCheck (by decide +kernel)
def s57Check := dagCheckNode s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) 2 s57States s57Moves s57Links s57Sample s57Tags
def s57RootAt (token : Nat) : Bool :=
  let s := rootState s57StockWords 4 token
  !dagAllowedRoot s57Witnesses s.2.1 || dagLocal s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) s ||
  dagRef 2 s57States s57Moves s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock0 : treeBlock 0 32 s57RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock32 : treeBlock 32 32 s57RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock64 : treeBlock 64 32 s57RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock96 : treeBlock 96 32 s57RootAt = true := by decide +kernel
theorem s57Roots : dagCheckRoots s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 2 s57States s57Moves s57Links 0) s57StockWords 4 = true := (@treeBlock_merge 0 64 64 s57RootAt (@treeBlock_merge 0 32 32 s57RootAt s57RootBlock0 s57RootBlock32) (@treeBlock_merge 64 32 32 s57RootAt s57RootBlock64 s57RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Block0 : treeBlock 0 2 s57Check = true := by decide +kernel
theorem s57Blocks : treeBlock 0 2 s57Check = true := s57Block0
theorem s57Known : Known s57Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s29Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 5 := by
  apply lowerDag _ _ _ _ s57Autos _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s58Mask : Nat := 0x6f7b
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 1, 2, 5, 6, 8, 9]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 6, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 6 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s59Mask : Nat := 0xf001ef
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 1, 4, 5, 6, 7, 8]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 7, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s38Fact]
def s59Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 20, 21, 23, 0, 0, 0, 0, 0, 0, 1, 3, 5, 7, 8, 22, 1, 1, 1, 1, 1, 1], rfl⟩
def s59Sample : (Nat × Nat) := (0x405c0e15028500606008082c000385c0a150185002060b00810000285c0615008502c06040080e000185c02150b0501006038080a000085c2c15040500e060280806000b05c1015038500a06018080200, 36)
def s59Witnesses := unpackWitnesses s59StockWords []
def s59Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s59Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s59Tags := dagTraceTags s59Mask 36 (dagTagBases s59StockWords 0x820820820082082082514514514249249249e38e38e381041041040c30c30c3 0x9094a425246214a528084210801210801084042108420e318c739c18c630843 36) 6 s59Data
def s59States := dagTrace s59Mask s59StockWords 6 s59Data
def s59MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s59Moves := dagMoves s59MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Autos : DagMovesOK s59Mask s59Goal 25 s59Moves := dagMovesOfCheck (by decide +kernel)
def s59Check := dagCheckNode s59Mask s59Goal s59Chart (dagKnownCloses s59Goal s59Cuts) 0 s59States s59Moves s59Links s59Sample s59Tags
def s59RootAt (token : Nat) : Bool :=
  let s := rootState s59StockWords 6 token
  !dagAllowedRoot s59Witnesses s.2.1 || dagLocal s59Mask s59Goal s59Chart (dagKnownCloses s59Goal s59Cuts) s ||
  dagRef 0 s59States s59Moves s59Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock0 : treeBlock 0 32 s59RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock32 : treeBlock 32 32 s59RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock64 : treeBlock 64 32 s59RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock96 : treeBlock 96 32 s59RootAt = true := by decide +kernel
theorem s59Roots : dagCheckRoots s59Mask s59Goal s59Chart (dagKnownCloses s59Goal s59Cuts) s59Witnesses (dagRef 0 s59States s59Moves s59Links 0) s59StockWords 6 = true := (@treeBlock_merge 0 64 64 s59RootAt (@treeBlock_merge 0 32 32 s59RootAt s59RootBlock0 s59RootBlock32) (@treeBlock_merge 64 32 32 s59RootAt s59RootBlock64 s59RootBlock96))
theorem s59Blocks : treeBlock 0 0 s59Check = true := rfl
theorem s59Known : Known s59Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s38Stock) s36Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 7 := by
  apply lowerDag _ _ _ _ s59Autos _ _ _ s59Known _ s59Roots s59Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59StockWords; decide +kernel
  · decide +kernel
  · simp only [s59Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s60Mask : Nat := 0x1b0037b
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 4, 5, 6, 8, 9]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 7, s60Goal)
def s60Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16be2b49ca307b9ac5a8e8498a219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 7 := by
  apply lowerRelabelMasked s60Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s61Mask : Nat := 0x1e003de
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 4, 6, 7, 8, 9]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 7, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := [s38Fact, s41Fact, s5Fact, s11Fact]
def s61Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 4, 6, 21, 23, 2, 2, 2, 2, 2, 2, 2, 1, 3, 7, 8, 9, 22, 24, 1, 1, 1, 1, 1], rfl⟩
def s61Sample : (Nat × Nat) := (0x10170385406060081030020385c06150081830040b00806170085430060b01012020085c30150b01812040400830170b0541206040100e020b05c1215040180e04018081217040540e06018100202, 35)
def s61Witnesses := unpackWitnesses s61StockWords []
def s61Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa8a8a8a8a8a89a988a7a78716961593c2304 0x106283c0a5031c38044f934398a0d01d358a0c3342c0a0a62925880831e1c07c692c158a8402b0c0bc202e040b4002b 8 3 12 5 1 4
def s61Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x31c9934862886285334402836292620231e201f292c162a102b102f002e002d002b0 i
def s61Tags := dagTraceTags s61Mask 35 (dagTagBases s61StockWords 0x21084210a108421080421084216318c63198c6318c60842108420c6318c63 0x111554442888044552222226441111000021199988031008ceee199880023 35) 6 s61Data
def s61States := dagTrace s61Mask s61StockWords 6 s61Data
def s61MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s61Moves := dagMoves s61MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Autos : DagMovesOK s61Mask s61Goal 25 s61Moves := dagMovesOfCheck (by decide +kernel)
def s61Check := dagCheckNode s61Mask s61Goal s61Chart (dagKnownCloses s61Goal s61Cuts) 17 s61States s61Moves s61Links s61Sample s61Tags
def s61RootAt (token : Nat) : Bool :=
  let s := rootState s61StockWords 6 token
  !dagAllowedRoot s61Witnesses s.2.1 || dagLocal s61Mask s61Goal s61Chart (dagKnownCloses s61Goal s61Cuts) s ||
  dagRef 17 s61States s61Moves s61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock0 : treeBlock 0 32 s61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock32 : treeBlock 32 32 s61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock64 : treeBlock 64 32 s61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock96 : treeBlock 96 32 s61RootAt = true := by decide +kernel
theorem s61Roots : dagCheckRoots s61Mask s61Goal s61Chart (dagKnownCloses s61Goal s61Cuts) s61Witnesses (dagRef 17 s61States s61Moves s61Links 0) s61StockWords 6 = true := (@treeBlock_merge 0 64 64 s61RootAt (@treeBlock_merge 0 32 32 s61RootAt s61RootBlock0 s61RootBlock32) (@treeBlock_merge 64 32 32 s61RootAt s61RootBlock64 s61RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Block0 : treeBlock 0 16 s61Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Block16 : treeBlock 16 1 s61Check = true := by decide +kernel
theorem s61Blocks : treeBlock 0 17 s61Check = true := (@treeBlock_merge 0 16 1 s61Check s61Block0 s61Block16)
theorem s61Known : Known s61Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s5Stock) s41Stock) s38Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 7 := by
  apply lowerDag _ _ _ _ s61Autos _ _ _ s61Known _ s61Roots s61Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s61StockWords; decide +kernel
  · decide +kernel
  · simp only [s61Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s62Mask : Nat := 0x1705c17
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 2, 4, 5, 6, 7, 9]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 7, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := [s44Fact, s42Fact, s9Fact, s12Fact, s18Fact]
def s62Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 10, 12, 20, 21, 0, 0, 0, 0, 0, 1, 11, 14, 22, 24, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s62Sample : (Nat × Nat) := (0x2150c0502c0c0702816040080830000c0542c1407030160a0081030020b0002c1507050160c0082830040b0081c0007054161400830300a0b0101c0205800161500850300c0b0281c04058080200, 35)
def s62Witnesses := unpackWitnesses s62StockWords []
def s62Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x320c8320c8320c8320c8320c8320c8320c8320c82f3b86d1b06a2a468194e418c630886117c9e17458560180601443d46910804 0x1318e2702848038998a12b142462846068800a110142101c46c5289881098ea06343a068700d0d8141f3343c02068070ec9a1c62936c4068c74c814980082ec5058cd0a8201403426c6a49880898e900281e03c3a4d46c960c63516c4028c94498e8802a0e050180782b1a84620060ee081d8083a80073 10 4 12 6 1 5
def s62Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x28c3145d8a2cc5156298b1044c762c69033458082e4d12c528620418ea00a500108628219a10100806846351b100cc746050301e1c9a8a4b04c6a2620119288c7440542028100f098d42c401077003b001d400e60 i
def s62Tags := dagTraceTags s62Mask 35 (dagTagBases s62StockWords 0x1020408109122448940810204052a54a95383060c180c183060c070e1c387 0xa69259450821841044618618e3000000000c71c61860618638e3420820821 35) 6 s62Data
def s62States := dagTrace s62Mask s62StockWords 6 s62Data
def s62MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s62Moves := dagMoves s62MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Autos : DagMovesOK s62Mask s62Goal 25 s62Moves := dagMovesOfCheck (by decide +kernel)
def s62Check := dagCheckNode s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) 40 s62States s62Moves s62Links s62Sample s62Tags
def s62RootAt (token : Nat) : Bool :=
  let s := rootState s62StockWords 6 token
  !dagAllowedRoot s62Witnesses s.2.1 || dagLocal s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) s ||
  dagRef 40 s62States s62Moves s62Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock0 : treeBlock 0 32 s62RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock32 : treeBlock 32 32 s62RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock64 : treeBlock 64 32 s62RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock96 : treeBlock 96 32 s62RootAt = true := by decide +kernel
theorem s62Roots : dagCheckRoots s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) s62Witnesses (dagRef 40 s62States s62Moves s62Links 0) s62StockWords 6 = true := (@treeBlock_merge 0 64 64 s62RootAt (@treeBlock_merge 0 32 32 s62RootAt s62RootBlock0 s62RootBlock32) (@treeBlock_merge 64 32 32 s62RootAt s62RootBlock64 s62RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Block0 : treeBlock 0 16 s62Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Block16 : treeBlock 16 16 s62Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Block32 : treeBlock 32 8 s62Check = true := by decide +kernel
theorem s62Blocks : treeBlock 0 40 s62Check = true := (@treeBlock_merge 0 16 24 s62Check s62Block0 (@treeBlock_merge 16 16 8 s62Check s62Block16 s62Block32))
theorem s62Known : Known s62Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s12Stock) s9Stock) s42Stock) s44Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 7 := by
  apply lowerDag _ _ _ _ s62Autos _ _ _ s62Known _ s62Roots s62Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s62StockWords; decide +kernel
  · decide +kernel
  · simp only [s62Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s63Mask : Nat := 0x1d0741d
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 2, 4, 5, 7, 8, 9]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 7, s63Goal)
def s63Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18adaf49ca307b96c6a928398a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 7 := by
  apply lowerRelabelMasked s63Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s64Mask : Nat := 0xf03de0
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 4, 5, 6, 7, 8]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 7, s64Goal)
def s64Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b92418828398a06b16a 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 7 := by
  apply lowerRelabelMasked s64Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s65Mask : Nat := 0x1705ee0
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [1, 2, 4, 5, 6, 7, 9]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 7, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := [s46Fact, s49Fact, s19Fact, s20Fact]
def s65Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 12, 20, 21, 6, 6, 6, 6, 6, 6, 6, 5, 7, 9, 11, 14, 22, 24, 5, 5, 5, 5, 5], rfl⟩
def s65Sample : (Nat × Nat) := (0x1615048500e0c028283006048540e1402830300a0b0180e1502850300c0b0281c060285430140b0301c0a0581830150b0501c0c0582812060b0541c1405830120a038181c1505850120c038280a06, 35)
def s65Witnesses := unpackWitnesses s65StockWords []
def s65Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x4e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c138268ca392320638c708c31820ac10803002004007e2fc1e93c1762ec1d0b91702dc5a9341662b1d602b1560ac15827439646c26804 0x1d9943a63472068e00a1c81a380286ec68d98d1ac963462066628c80757004316345c020bc0a1800e2f0345c050ac0a1698e2902850068b4cd1381a260284a038b24b15b102a32a52628a00753809260084a06891901199a2204042050824b0fb1a9e6203a66a70cd0d99506314340524404820089200833258618d4bb10163352a63c14c50a01a9301d240242c04488041092c1ec6a3988069948c31e16628280d4481a0802a0e03a180482808840080607e080f8081e8003b 11 4 12 6 1 5
def s65Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328958d240348c0a22634858d1f92c75881d31474075d6346c0715034500a13334364b0a62028ca8a31428074a01228020a034219004334101004028124b036350d88033350ccd0332a0c0a4392c098d4262008cd4231e080d4201d0804820080a4b0163505880132904c781314040d41034040a8101d04048101104020103f000f8003d000ec0 i
def s65Tags := dagTraceTags s65Mask 35 (dagTagBases s65StockWords 0x8421084246318c6315294a52958c6318c60c6318c63042108421 0x991555550899111114000088881111000021199988020008cccc3b9880467 35) 6 s65Data
def s65States := dagTrace s65Mask s65StockWords 6 s65Data
def s65MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s65Moves := dagMoves s65MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Autos : DagMovesOK s65Mask s65Goal 25 s65Moves := dagMovesOfCheck (by decide +kernel)
def s65Check := dagCheckNode s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) 60 s65States s65Moves s65Links s65Sample s65Tags
def s65RootAt (token : Nat) : Bool :=
  let s := rootState s65StockWords 6 token
  !dagAllowedRoot s65Witnesses s.2.1 || dagLocal s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) s ||
  dagRef 60 s65States s65Moves s65Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock0 : treeBlock 0 32 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock32 : treeBlock 32 32 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock64 : treeBlock 64 32 s65RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65RootBlock96 : treeBlock 96 32 s65RootAt = true := by decide +kernel
theorem s65Roots : dagCheckRoots s65Mask s65Goal s65Chart (dagKnownCloses s65Goal s65Cuts) s65Witnesses (dagRef 60 s65States s65Moves s65Links 0) s65StockWords 6 = true := (@treeBlock_merge 0 64 64 s65RootAt (@treeBlock_merge 0 32 32 s65RootAt s65RootBlock0 s65RootBlock32) (@treeBlock_merge 64 32 32 s65RootAt s65RootBlock64 s65RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block0 : treeBlock 0 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block16 : treeBlock 16 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block32 : treeBlock 32 16 s65Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Block48 : treeBlock 48 12 s65Check = true := by decide +kernel
theorem s65Blocks : treeBlock 0 60 s65Check = true := (@treeBlock_merge 0 32 28 s65Check (@treeBlock_merge 0 16 16 s65Check s65Block0 s65Block16) (@treeBlock_merge 32 16 12 s65Check s65Block32 s65Block48))
theorem s65Known : Known s65Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s19Stock) s49Stock) s46Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 7 := by
  apply lowerDag _ _ _ _ s65Autos _ _ _ s65Known _ s65Roots s65Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s65StockWords; decide +kernel
  · decide +kernel
  · simp only [s65Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s66Mask : Nat := 0x1b06f60
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [1, 2, 4, 5, 6, 8, 9]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 6, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s49Fact]
def s66Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 20, 21, 23, 6, 6, 6, 6, 6, 6, 6, 5, 8, 9, 11, 13, 14, 24, 5, 5, 5, 5, 5], rfl⟩
def s66Sample : (Nat × Nat) := (0x16170485410140282830060485c101502850300a070181017028543014070281a060285c3015070501a0a058183017070541a140582812060705c1a1505850120a040181a17058541214040280a06, 35)
def s66Witnesses := unpackWitnesses s66StockWords []
def s66Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xc30b69964796383 0xc6508070f8e572830685c7081a4f341868217822e805b 6 2 10 4 1 4
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0xe6c72868f1c41a20d08bc05d02d8 i
def s66Tags := dagTraceTags s66Mask 35 (dagTagBases s66StockWords 0x21084210825294a529318c6318dce739ce7042108421042108421 0x999999910888888994000088881111000021111100020119ddcc3b9880467 35) 5 s66Data
def s66States := dagTrace s66Mask s66StockWords 5 s66Data
def s66Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307a50c299cd3a96418820 5 i.val)
def s66Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307a50c299cd3a96418820 5 i.val)
def s66MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x40, 4), (0x20, 6), (0x300, 5), (0x100000, 1), (0x1800000, 0)], [(0x800, 6), (0x400, 4), (0x6000, 5), (0x200000, 1)])], s66Move0Map, s66Move0Inverse)]
def s66Moves := dagMoves s66MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Autos : DagMovesOK s66Mask s66Goal 25 s66Moves := dagMovesOfCheck (by decide +kernel)
def s66Check := dagCheckNode s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) 9 s66States s66Moves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool :=
  let s := rootState s66StockWords 5 token
  !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s ||
  dagRef 9 s66States s66Moves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 32 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock32 : treeBlock 32 32 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock64 : treeBlock 64 32 s66RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock96 : treeBlock 96 32 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal s66Chart (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 9 s66States s66Moves s66Links 0) s66StockWords 5 = true := (@treeBlock_merge 0 64 64 s66RootAt (@treeBlock_merge 0 32 32 s66RootAt s66RootBlock0 s66RootBlock32) (@treeBlock_merge 64 32 32 s66RootAt s66RootBlock64 s66RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Block0 : treeBlock 0 9 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 9 s66Check = true := s66Block0
theorem s66Known : Known s66Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s49Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 6 := by
  apply lowerDag _ _ _ _ s66Autos _ _ _ s66Known _ s66Roots s66Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66StockWords; decide +kernel
  · decide +kernel
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s67Mask : Nat := 0x17b8017
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 3, 4, 5, 6, 7, 9]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 7, s67Goal)
def s67Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1710480939ac5a928398b184de3b5714 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 7 := by
  apply lowerRelabelMasked s67Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s68Mask : Nat := 0x1de801d
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 3, 4, 5, 7, 8, 9]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 7, s68Goal)
def s68Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1510c80839ac5a928398b194de1b5f14 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 7 := by
  apply lowerRelabelMasked s68Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s69Mask : Nat := 0x1ef001e
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 3, 4, 6, 7, 8, 9]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 7, s69Goal)
def s69Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3104947b9ac5a92839a5184cb7b5700 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 7 := by
  apply lowerRelabelMasked s69Rows s61Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s70Mask : Nat := 0x701ce7
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 1, 2, 4, 5, 6, 7]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 7, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s46Fact, s42Fact, s27Fact, s14Fact]
def s70Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 10, 12, 20, 21, 0, 0, 0, 0, 0, 1, 5, 7, 11, 22, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s70Sample : (Nat × Nat) := (0x2150b050160c038280a06008082c000b0541614038300a0a008182c02058001615038500a0c008282c06058080e00038540a14008302c0a058180e02028000a15008502c0c058280e06028080200, 35)
def s70Witnesses := unpackWitnesses s70StockWords []
def s70Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x162c58a3424c180e5184 0x904120f231c3e386cacb8a101218f421a822d003a 7 3 10 4 1 4
def s70Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1eb8e4c7165671420911e80d405a01d0 i
def s70Tags := dagTraceTags s70Mask 35 (dagTagBases s70StockWords 0x48912244a244891222952a54a9c183060c060c1830602040810203060c183 0xa69259452925945148410410c2430820820410c20820618638e3420820821 35) 6 s70Data
def s70States := dagTrace s70Mask s70StockWords 6 s70Data
def s70MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s70Moves := dagMoves s70MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Autos : DagMovesOK s70Mask s70Goal 25 s70Moves := dagMovesOfCheck (by decide +kernel)
def s70Check := dagCheckNode s70Mask s70Goal s70Chart (dagKnownCloses s70Goal s70Cuts) 10 s70States s70Moves s70Links s70Sample s70Tags
def s70RootAt (token : Nat) : Bool :=
  let s := rootState s70StockWords 6 token
  !dagAllowedRoot s70Witnesses s.2.1 || dagLocal s70Mask s70Goal s70Chart (dagKnownCloses s70Goal s70Cuts) s ||
  dagRef 10 s70States s70Moves s70Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootBlock0 : treeBlock 0 32 s70RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootBlock32 : treeBlock 32 32 s70RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootBlock64 : treeBlock 64 32 s70RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70RootBlock96 : treeBlock 96 32 s70RootAt = true := by decide +kernel
theorem s70Roots : dagCheckRoots s70Mask s70Goal s70Chart (dagKnownCloses s70Goal s70Cuts) s70Witnesses (dagRef 10 s70States s70Moves s70Links 0) s70StockWords 6 = true := (@treeBlock_merge 0 64 64 s70RootAt (@treeBlock_merge 0 32 32 s70RootAt s70RootBlock0 s70RootBlock32) (@treeBlock_merge 64 32 32 s70RootAt s70RootBlock64 s70RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Block0 : treeBlock 0 10 s70Check = true := by decide +kernel
theorem s70Blocks : treeBlock 0 10 s70Check = true := s70Block0
theorem s70Known : Known s70Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s27Stock) s42Stock) s46Stock) s36Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 7 := by
  apply lowerDag _ _ _ _ s70Autos _ _ _ s70Known _ s70Roots s70Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70StockWords; decide +kernel
  · decide +kernel
  · simp only [s70Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s71Mask : Nat := 0xe039ce
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 1, 2, 4, 6, 7, 8]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 7, s71Goal)
def s71Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xb306b8a4e5183dca495a81dc8c38ac0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 7 := by
  apply lowerRelabelMasked s71Rows s61Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s72Mask : Nat := 0x1906739
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 1, 2, 4, 5, 8, 9]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 6, s72Goal)
def s72Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x555a80ace51825cfc110d65c6b39841 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 6 := by
  apply lowerRelabelMasked s72Rows s66Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s73Mask : Nat := 0x1a06b5a
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 1, 2, 4, 6, 8, 9]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 6, s73Goal)
def s73Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16a4e5183d8a3a1a51dd2e1130658035 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 6 := by
  apply lowerRelabelMasked s73Rows s58Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s74Mask : Nat := 0x1c0739c
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [0, 1, 2, 4, 7, 8, 9]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 6, s74Goal)
def s74Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a4e5183d6a33925c11a80dc6c382c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 6 := by
  apply lowerRelabelMasked s74Rows s58Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s75Mask : Nat := 0x7380e7
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [0, 1, 3, 4, 5, 6, 7]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 7, s75Goal)
def s75Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xfc1414bce4e6c1860d62b38aca4a083 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 7 := by
  apply lowerRelabelMasked s75Rows s65Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s76Mask : Nat := 0xe701ce
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [0, 1, 3, 4, 6, 7, 8]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 6, s76Goal)
def s76Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6b16a4a2451dcf120ac680035 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 6 := by
  apply lowerRelabelMasked s76Rows s58Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s77Mask : Nat := 0x19c8339
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 1, 3, 4, 5, 8, 9]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 7, s77Goal)
def s77Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x5b3e80ac60e6a593c110b95c6a39841 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 7 := by
  apply lowerRelabelMasked s77Rows s65Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s78Mask : Nat := 0x1ce039c
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [0, 1, 3, 4, 7, 8, 9]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 6, s78Goal)
def s78Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x15a41ee6b16a344e5b0a480dc7348304 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 6 := by
  apply lowerRelabelMasked s78Rows s58Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s79Mask : Nat := 0x1f003ff
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [0, 1, 4, 5, 6, 7, 8, 9]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79StockWords, 8, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := [s59Fact, s61Fact]
def s79Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 6, 20, 21, 23, 0, 0, 0, 0, 0, 1, 3, 5, 7, 8, 9, 22, 24, 1, 1, 1, 1], rfl⟩
def s79Sample : (Nat × Nat) := (0x185002060c0102c02048000a170185402140c0182c040480810000185c02150c0502c060481010020380002170c0542c14048181004038080a000c05c2c15048501006038100a02018002c17048541014038180a04018080200, 40)
def s79Witnesses := unpackWitnesses s79StockWords []
def s79Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s79Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s79Tags := dagTraceTags s79Mask 40 (dagTagBases s79StockWords 0x20408102040408102040102040810242850a14288912244891870e1c387040810204083870e1c387 0x28a28a2820821841049210412492484104100001040000410430c30c30400c30e3cf3cc30c100083 40) 7 s79Data
def s79States := dagTrace s79Mask s79StockWords 7 s79Data
def s79MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s79Moves := dagMoves s79MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Autos : DagMovesOK s79Mask s79Goal 25 s79Moves := dagMovesOfCheck (by decide +kernel)
def s79Check := dagCheckNode s79Mask s79Goal s79Chart (dagKnownCloses s79Goal s79Cuts) 0 s79States s79Moves s79Links s79Sample s79Tags
def s79RootAt (token : Nat) : Bool :=
  let s := rootState s79StockWords 7 token
  !dagAllowedRoot s79Witnesses s.2.1 || dagLocal s79Mask s79Goal s79Chart (dagKnownCloses s79Goal s79Cuts) s ||
  dagRef 0 s79States s79Moves s79Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock0 : treeBlock 0 64 s79RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock64 : treeBlock 64 64 s79RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock128 : treeBlock 128 64 s79RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock192 : treeBlock 192 64 s79RootAt = true := by decide +kernel
theorem s79Roots : dagCheckRoots s79Mask s79Goal s79Chart (dagKnownCloses s79Goal s79Cuts) s79Witnesses (dagRef 0 s79States s79Moves s79Links 0) s79StockWords 7 = true := (@treeBlock_merge 0 128 128 s79RootAt (@treeBlock_merge 0 64 64 s79RootAt s79RootBlock0 s79RootBlock64) (@treeBlock_merge 128 64 64 s79RootAt s79RootBlock128 s79RootBlock192))
theorem s79Blocks : treeBlock 0 0 s79Check = true := rfl
theorem s79Known : Known s79Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s61Stock) s59Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 8 := by
  apply lowerDag _ _ _ _ s79Autos _ _ _ s79Known _ s79Roots s79Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s79StockWords; decide +kernel
  · decide +kernel
  · simp only [s79Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s80Mask : Nat := 0x1f07fe0
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [1, 2, 4, 5, 6, 7, 8, 9]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80StockWords, 8, s80Goal)
def s80Cuts : List (Nat × List Nat × Nat × Nat) := [s64Fact, s65Fact]
def s80Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 12, 20, 21, 23, 6, 6, 6, 6, 6, 6, 5, 7, 8, 9, 11, 13, 14, 22, 24, 5, 5, 5], rfl⟩
def s80Sample : (Nat × Nat) := (0x2850300c0b0281c060385c0a150c0502c0c070281a060285c30150b0501c0c0682816060c05c2c15070501a0c0582812060b05c1c1506850160c0482810060705c1a1505850120c040280e060685c161504850100c038280a06, 40)
def s80Witnesses := unpackWitnesses s80StockWords []
def s80Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s80Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s80Tags := dagTraceTags s80Mask 40 (dagTagBases s80StockWords 0x82082082041041041041451451451a28a28a28a8e38e38e3861861861861041041041 0x5294a5290800421094a42908420042000108421084200000016318c2000010c739ce308c200431cf 40) 7 s80Data
def s80States := dagTrace s80Mask s80StockWords 7 s80Data
def s80MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s80Moves := dagMoves s80MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Autos : DagMovesOK s80Mask s80Goal 25 s80Moves := dagMovesOfCheck (by decide +kernel)
def s80Check := dagCheckNode s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) 0 s80States s80Moves s80Links s80Sample s80Tags
def s80RootAt (token : Nat) : Bool :=
  let s := rootState s80StockWords 7 token
  !dagAllowedRoot s80Witnesses s.2.1 || dagLocal s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) s ||
  dagRef 0 s80States s80Moves s80Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock0 : treeBlock 0 64 s80RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock64 : treeBlock 64 64 s80RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock128 : treeBlock 128 64 s80RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock192 : treeBlock 192 64 s80RootAt = true := by decide +kernel
theorem s80Roots : dagCheckRoots s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) s80Witnesses (dagRef 0 s80States s80Moves s80Links 0) s80StockWords 7 = true := (@treeBlock_merge 0 128 128 s80RootAt (@treeBlock_merge 0 64 64 s80RootAt s80RootBlock0 s80RootBlock64) (@treeBlock_merge 128 64 64 s80RootAt s80RootBlock128 s80RootBlock192))
theorem s80Blocks : treeBlock 0 0 s80Check = true := rfl
theorem s80Known : Known s80Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s65Stock) s64Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 8 := by
  apply lowerDag _ _ _ _ s80Autos _ _ _ s80Known _ s80Roots s80Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80StockWords; decide +kernel
  · decide +kernel
  · simp only [s80Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s81Mask : Nat := 0xf03def
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [0, 1, 2, 4, 5, 6, 7, 8]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 8, s81Goal)
def s81Cuts : List (Nat × List Nat × Nat × Nat) := [s70Fact, s71Fact]
def s81Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 10, 12, 20, 21, 23, 0, 0, 0, 0, 1, 3, 5, 7, 8, 11, 13, 22, 1, 1, 1, 1], rfl⟩
def s81Sample : (Nat × Nat) := (0x385c0a1501850020c0b0281a060580810000285c0615008502c0c068281606040080e000185c02150b0501a0c058281006038080a000085c2c1506850160c040280e060280806000b05c1a1505850100c038280a06018080200, 40)
def s81Witnesses := unpackWitnesses s81StockWords []
def s81Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s81Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s81Tags := dagTraceTags s81Mask 40 (dagTagBases s81StockWords 0x8080808080121212121244444444442929292929e0e0e0e0e0181818181804040404040303030303 0x254a9429528811224488122448902140800102040810204080060c183060c183070e1c3060c08103 40) 7 s81Data
def s81States := dagTrace s81Mask s81StockWords 7 s81Data
def s81MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s81Moves := dagMoves s81MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Autos : DagMovesOK s81Mask s81Goal 25 s81Moves := dagMovesOfCheck (by decide +kernel)
def s81Check := dagCheckNode s81Mask s81Goal s81Chart (dagKnownCloses s81Goal s81Cuts) 0 s81States s81Moves s81Links s81Sample s81Tags
def s81RootAt (token : Nat) : Bool :=
  let s := rootState s81StockWords 7 token
  !dagAllowedRoot s81Witnesses s.2.1 || dagLocal s81Mask s81Goal s81Chart (dagKnownCloses s81Goal s81Cuts) s ||
  dagRef 0 s81States s81Moves s81Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock0 : treeBlock 0 64 s81RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock64 : treeBlock 64 64 s81RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock128 : treeBlock 128 64 s81RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock192 : treeBlock 192 64 s81RootAt = true := by decide +kernel
theorem s81Roots : dagCheckRoots s81Mask s81Goal s81Chart (dagKnownCloses s81Goal s81Cuts) s81Witnesses (dagRef 0 s81States s81Moves s81Links 0) s81StockWords 7 = true := (@treeBlock_merge 0 128 128 s81RootAt (@treeBlock_merge 0 64 64 s81RootAt s81RootBlock0 s81RootBlock64) (@treeBlock_merge 128 64 64 s81RootAt s81RootBlock128 s81RootBlock192))
theorem s81Blocks : treeBlock 0 0 s81Check = true := rfl
theorem s81Known : Known s81Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s71Stock) s70Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 8 := by
  apply lowerDag _ _ _ _ s81Autos _ _ _ s81Known _ s81Roots s81Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s81StockWords; decide +kernel
  · decide +kernel
  · simp only [s81Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s82Mask : Nat := 0x1d077bd
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [0, 1, 2, 4, 5, 7, 8, 9]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82StockWords, 8, s82Goal)
def s82Cuts : List (Nat × List Nat × Nat × Nat) := [s63Fact, s74Fact, s37Fact, s40Fact, s47Fact, s24Fact, s13Fact]
def s82Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 10, 12, 20, 23, 0, 0, 0, 0, 0, 3, 5, 7, 8, 9, 13, 14, 22, 24, 3, 3, 3], rfl⟩
def s82Sample : (Nat × Nat) := (0x1830300a0b0101c02068000a1701850300c0b0281c040680812000185c30140b0301c0a0681012020400030170b0501c0c068281204040080e000b05c1c1406830120a040100e02028001c1706850120c040280e04028080600, 40)
def s82Witnesses := unpackWitnesses s82StockWords []
def s82Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309309219119109018f18e18e08e08e08e08e08e08d18d08d08c18758618608518508058007f17e17d17c17b17927727617517507417317217116f26f06e16c26a26a06916906816626516326215f35f05a55a05735525415315125014f14d24c14394214023883803623332f42c32a22551e716813305e005 0x7001c7001c6e0286f0286e6346d6346b01c6d92c696206c01e63011600086b01c640286a92c693146301d680125f008676346663465028646346203463328610106393462034620346101c616286001c5f3285e0345d3285c0285b6345a6405963458c405634058c405762856c40550345503453c404b3405494053c40529405162450c384f92c4e62a4d32a4c02a4bc404a640480344964048034463344734046629456204494043c4043c40429343933441c384092c3f62a3e32a3d3283c02a3101d2e0112b0083b3403a63433040396353863437620363143203530029350122a0083463433040323402f0342d01031934303402f0342c0102e6342d0342c0282b3282a0342964c286342734c263402504024c4123c382293621635206201f3361e0361dc411cc381b9361a6411964018620173361603615629146201334012f4411c42109420f6350e6340d6200c3420b3400a31e0904208035070290601105008040fd030ed020dd010bd0007d 12 4 12 7 1 5
def s82Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0xe4d02894c69264b1f00f3e01c7b258e4c51c809396346ec68d80a1ab1a3493462068c18a1680e2c32856068a8ca14814296344ec80998d136202362843880800d0fca01dc403928071890e61c1a92c34c5468ca8d0151ac4030c8061900b81a173402ac5251880a4a013c4023268470e07c960f62a1e6543cca078150f3401cc68358d4631a0c6201862830048631a0a04014680264d041a00803410c681c0d03814073280c068199302b1a0534c0a680141002e2084c380926c118d42310043360806c131041e1c0393606c820d9001b10033360606c0d8a413100234005e88071080ca10163502c680588009a1013400263c04108081a810290202204020087e800ed001ba002f4003e80 i
def s82Tags := dagTraceTags s82Mask 40 (dagTagBases s82StockWords 0x2040810204040810204091224489124a952a54a9060c183060c183060c1800000000003870e1c387 0x51555514508a28a28a292082086104040000008261861820001861861860041061c79e8208000001 40) 7 s82Data
def s82States := dagTrace s82Mask s82StockWords 7 s82Data
def s82MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s82Moves := dagMoves s82MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Autos : DagMovesOK s82Mask s82Goal 25 s82Moves := dagMovesOfCheck (by decide +kernel)
def s82Check := dagCheckNode s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) 113 s82States s82Moves s82Links s82Sample s82Tags
def s82RootAt (token : Nat) : Bool :=
  let s := rootState s82StockWords 7 token
  !dagAllowedRoot s82Witnesses s.2.1 || dagLocal s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) s ||
  dagRef 113 s82States s82Moves s82Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock0 : treeBlock 0 64 s82RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock64 : treeBlock 64 64 s82RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock128 : treeBlock 128 64 s82RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock192 : treeBlock 192 64 s82RootAt = true := by decide +kernel
theorem s82Roots : dagCheckRoots s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) s82Witnesses (dagRef 113 s82States s82Moves s82Links 0) s82StockWords 7 = true := (@treeBlock_merge 0 128 128 s82RootAt (@treeBlock_merge 0 64 64 s82RootAt s82RootBlock0 s82RootBlock64) (@treeBlock_merge 128 64 64 s82RootAt s82RootBlock128 s82RootBlock192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block0 : treeBlock 0 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block16 : treeBlock 16 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block32 : treeBlock 32 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block48 : treeBlock 48 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block64 : treeBlock 64 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block80 : treeBlock 80 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block96 : treeBlock 96 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block112 : treeBlock 112 1 s82Check = true := by decide +kernel
theorem s82Blocks : treeBlock 0 113 s82Check = true := (@treeBlock_merge 0 64 49 s82Check (@treeBlock_merge 0 32 32 s82Check (@treeBlock_merge 0 16 16 s82Check s82Block0 s82Block16) (@treeBlock_merge 32 16 16 s82Check s82Block32 s82Block48)) (@treeBlock_merge 64 32 17 s82Check (@treeBlock_merge 64 16 16 s82Check s82Block64 s82Block80) (@treeBlock_merge 96 16 1 s82Check s82Block96 s82Block112)))
theorem s82Known : Known s82Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s24Stock) s47Stock) s40Stock) s37Stock) s74Stock) s63Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 8 := by
  apply lowerDag _ _ _ _ s82Autos _ _ _ s82Known _ s82Roots s82Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [s82Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s83Mask : Nat := 0x1f07fff
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83StockWords : List Nat := projectDAGStock s83Mask sBase [0, 1, 2, 4, 5, 6, 7, 8, 9]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83StockWords, 10, s83Goal)
def s83Cuts : List (Nat × List Nat × Nat × Nat) := [s81Fact, s82Fact, s79Fact, s80Fact, s60Fact, s62Fact, s71Fact, s66Fact, s72Fact, s73Fact, s30Fact, s31Fact, s38Fact, s39Fact, s45Fact, s46Fact, s48Fact, s57Fact, s55Fact, s37Fact, s43Fact, s47Fact, s22Fact, s23Fact]
def s83Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 6, 10, 12, 20, 21, 23, 0, 0, 0, 1, 3, 5, 7, 8, 9, 11, 13, 14, 22, 24, 1], rfl⟩
def s83Sample : (Nat × Nat) := (0x681816040480810000085c30150b0501c0c0682816060481010020380030170b0541c1406830160a048181004038080a000b05c1c1506850160c048281006038100a02018001c1706854161404830100a038180a04018080200, 40)
def s83Witnesses := unpackWitnesses s83StockWords []
def s83Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x18900c4806240312018900c4806240312018900c4806240312018900c470e238311c188e0c460e2303118188c0c46062303118188c0c46062303118188a1c440e218710c18860c420e210310438801c3f0e1f830fc187e0c3e0e1f030f8187c0c3b1e1d830e838740c390e1c070e018700c38061c030e018700c38061c030e018700c38061c030e0186e1c360e1a870d038680c34061a030d018680c34061a030d018680c34061a030d018680c34061a030d018680c34061a030cc38641c310e18070bc385c1c2e0617030b8185a1c2c0e150b0a818540c2a06148709c584e0c2706130709058461c220e110308438401c1f0e0f8307c183e0c1f060f8307c183c1c1d0e0e0706c38341c1a060c87060382e1c17060b07058182a1c140e098704838221c100e0787038381c0c0e060703038181c0c0d0e060703018180c0c06060303018180c0c06060303018180c0c06060303018180c0c06060303018180c0c06060303018180c0c06058702838121c0906038b01458081c030e018300c18060c020e008700037fe1bfe0dff02ff817fc0bfe05ff02ff437fa0bfd05fe82ff417fa0bfd05fe82ff417fa0bfd05fe06fec37f41bf90dfc06fe017f00bf805fc02fe017f00bf805fc02fe017f00bf805fb86fd837ea1bf40df986fcc17e60bf305f982fcc17e60bf305f982fcc17e60bf305f982fcc17e60bf20df886fc417e20bf105f806fbc37dc1bed0df682fb417d81beb0df506fa437d01be805f386f9837cc0be605f302f9437ca0be505f282f9037c61be20df086f8037be1bdf05ef06f7437b81bdc05ed86f6c17b41bda05ec86f6037ae1bd60dea86f5037a61bd20de902f4437a01bcf0de706f3437981bcb0de506f2437901bc70de306f1437862bc20de086f0037765bba0ddc86ee417701bb70ddb82ed8376a1bb40dda02ecc37641bb205d886ec417601baf0dd706eb437581bab0dd582ea837521ba80dd402e9c374a2ba40dd202e8c373c5b9d0dcb1ee58172a1b9505c98ae4c17203b8b2dc506e2437120b8905c482e24170e2b860dc18ee0c17060b820dc102e0437001b7b2dbd82ddc96ec1b750db892dc416de2b6a2db486da036d00b6805b386d9836c82b6215ae1ad6c36b41b552da90ed4436a01b5005a802d38569a1b4c0da222d0856821b400d9f0acf436781b353d998acc456585b2b0d948aca0364e1b27059192c8c16460b2305908ac78763a1b1b158c8ac64162e2b160d8a86c5036261b13058982c38b61c0b0b1d848ac1c560c1b06058302c18160c0b06058302c18160c0b06058302c18160c0b06058302c18160a1b05058206c0c36041b02058102c0436001aff0d7f06bf435fa0afd057e82bf415fa0afc0d7d86bec15f60afa0d7d02be435f20af9057c82be415f20af9057c82be035ee1af7057b06bd435e81af4057a02bd015e80af30d7906bc435e01aef0d7706bb435d81aea157502ba815d40aea057502ba815d40aea057486ba035d00ae70d7306b9435ca0ae5057282b9415c81ae4057186b8835c40ae10d7006b8015c00ae0056e8eb7415b81adb0d6d82b6835b40ad90d6b8ab5455a43ad015668eb3035942ac71d628ab0c55841ac0155f0aaf055761abb055d06ae435701ab70d5b06ad8156c0ab50d5a82ad415681ab30d5906ab0d5580aab0d5582aa835486aa11d4e92a6875302a970d4b06a54352a0a940d4986a4835221a91054806a40151c2a8d0d4606a3015180a8c054602a24750e2a8515410ea0435001a800540029f854f44a78153b869d834e82a711d38069bc34dc1a6c1535869a454ce2a6515318a98074bc2a5c152d8696074ac2a54152986944549c3a4c15250a91894863a41151f8a8f8347c0a3d0d1e068ec34741a390d1c828dc546c1a350d198a8cc14660a330519068c434601a2f0d17068b8145a1a2d0516068b014561a262d128689034461a220d110288814440a210d1082880343e1a1e0d0e8687034380a1c050e0287014380a1b0d0d0686814321a19050c82860342e1a17050b82858342a1a15050a8285034280a130d088a840341c2a0d0d068283034161a0a0d050281c740c1a0415020280c34041a0205010280814040a020500867fc53fa29fd04fe067ec33f229f61cf98e7c833e409f204f9027c813e409f204f9027c433e019ef0cf7827b833da19ec0cf5867a833d409e90cf48279c53cc19e50cf20678853c029de14ee0a76853b219d80ceb8675833aa19d504e98a74c13a039ce14e686728738e39c41ce08e6f8737829bc04da9e6d4136439b014d70a6b4335819ab0cd5066a4335209a904d4826a4135209a904d4826a4135209a904d40669c334a29a314d08a6651332099904cb8a650732429910cc4a2624130c398414c08e60032fe197e0cbe0a5ec32f419733cb9825c072dc296c14b5865a832d219680cb4025a012ce196704b30659432ca096504b28259412c6296304b18258832c2196104b08258412c0196004b00258012be195f04af8257c12be095e0caf0257432ba095d04ae8257032b6195a0cac8656412b019570cab0655432aa09540caa0254c32a4195204a90253c729a294b14a48a520328e19441ca0124fc3276493a0c9b8e4d45266293114978a4b8325a192a1c940a488d240291a348c0a4585222590c2c831a408920408ff1c7e0e3e851ea58f314788a3b491d058e614718e38831c408e10c6e9235cd1aa28d02c651a318918828c2145e962dcd16e08b514598a2c8316028ae14558e2a4514a48a02c4f0a27051304896144a0a24c312228900c47862345116288914411e20050fc287b1c3c8a1d870e8286e34351219c70c64861142f0e16c70b4185814291a14430a20851042882144109c384d0c250e11c708a28402c1e8e0e0b06c28331c180e0acb05418271c1306084b03e281a2c0b8e058302828111c0692001affe17fb23fd05fe42fee27f513fa05fc46fe017ee13f609fa84fd217e523f205f7cafb077d233e2b5f048f7857b253d239e846f3097913bc789e28af12178523be25df00ef8077c03be01df00ef8077c03bd85de82ef0277613bb01dd80eec07750bba05dcc2ee607720bb885dc40ee0176d1bb605dac2ed4176a03b501da42ed207680bb385d9c0ecc17650bb205d900ec6176303b181d8c0ec417610bb081d802ec0076003b001d800ec0076003b001d800ec0075f0baf05d780eba175c0bae01d6c2eb417590bac05d600eb007570baa89d502ea237500ba709d304e96174723a305d104e842740139f09cf42e78173a139c09cd84e6a17340b9985cc82e60272f0b9705cac6e5227261b9285c902e40471d1b8d89c682e321719038b89c582e2827130b8905c442e220711038881c402e1e170f038705c342e1a070c0b8585c244e1207080b8309c088e0026fd1b7d89be82df026f51b790dbbc6dda26ed037605bb00dd426e71b7289b8c4dc606e303700db784db826db0b6d81b6c0db416d90b6c05b546daa06d5036a05b484da026cd1b650db280d8e36c703620db008d7846b91b5a15abcad5e06aa2b5311a84ad3a469a1b4c09a546d2a0693134889a402d1a36882b428da086cfe3677433a0d9d00ce6166f23360d9a46cce266323308997c4cbe065d132e059700cb6165a0b2c85950aca2365103270d924ac8a4641231e158e08c6e16332317158a88c4c462223100986cac2e46122b08858386c1636091303898182c0c06022300857f86bee75f41af88d7b86bd445ea02f4097984bc825e30af08977c4bbe05dd12ee057684bb405d812eb857582baa15d40aea017500ba805d402ea017500ba805d402ea017500ba805d212e8097384b9635c912e3897182b8445bf1adf816fc0b7835bc02de016ec2b7605ba0adc096d84b6825b212d7116b80b5c05ab1ad5816a82b4c45a12acf896706b34259812ca8d64c4b1e458b22c4896186afc857642bb015d04ae6157112b70d5b04ad235680ab4015984ac2555f12ae0d5646aac355222a8855386a8c85450aa0914f86a744538129b094cc6a64152e2293214904a3e551b228b914506a14a5081283854144a0624fe2a7e093e089ec24f50a7a053c849dc44e832728d38489b854d82266ad30d497c54bc125d092e4296e24b41a59852c4496014ae125511294a946249f224e89264892e24960a498d238a9125487124289210290424810a3f891f068f4247a023b8d1d068e424720239011c428e0147002351919c68c644601a2e1116c28b224561a2a09144689c34483222110f8c874443432181108da844141d2a0c9105c4824540c32029cff8e7ee73ea69f310f80c7ae93c971e290ef1276693b019d610ea4674e23a229ce18e58c726338e29c58ce092700237c21bc10dd466da835d81ad0cd6426b0135709ab80d5446a2435101a788d3c069a234d01a50cd28068e334321a00ccf086742338119b84cd8265e732c199508ca4264e2324199108c80463c231b198c0cc5c262c1316018b00c58062a1314098908c442620130f09860cc2846140307198304c18060a1300297d18bcce5da62e7317098b6cc5a872ce316494b08e57672b6295720aac654a62a0294d18a4ce51a628b114504a24250a42840941089f884f82278213b849d824e8226e31358c990e4c42260112e1095ca4aa225311288892cc48e42441921088f4a46c723221159c89c8444521f190c98860242e121419081083c2418320821028c810240422010900047fc23fc11fd08fe807f403fa01fc08fd847ec03ee41f510f7987b063d801eb08f4887a023ce11e418f01077083b611d910ec0474ca3a601cd30e414701037271b330d714695233e619458c4ac608e2f8617250b6185a462ca416408ae2056462aa415120a6905248290114328a0884f8627061351898144aca24a6121208ba8454420b0101207e143c181da30ed00749039861c630e2086e1836841aa50d408681032ca19600c818640031c218c10c410608c2f4817430b71851d0274c12e608f40449820500fe207e083d8c1e440e8507210378c1b440d8106538318818820bc405b18273411ce080703368180c0a1004a302310100c0784001e 0x6a618e3520041a90650d4a3286a53143538031a94650d4e31c6a71943530c71a98034d4a00e6a40043528ca1a90020d480286a401435200a1a90038d486286a30083518071a8c050d4401c6a100835080d1a84650d4631c6a131a3518c71a8c638d423346a318e3518ca1a88668d463286a349a35118d1a88650d4231c6a119a34f98a1a78050d3c01c69f19434f98d1a7c638d3e32869f31434f8c71a7c668d403346a049a35018a1a7c650d3e63469e01a34f00a1a78068d3c03469c01434e0071a70668d3a32869b01434e8c71a6c038d3a33469b19a34e98d1a75268d3a63469d31434e98d1a70c50d3863469c49a34e18d1a70c50d3863469b31a34da4d1a6cc68d3662869b31a34c8071a60020d2a02868d00e34900719fc020d3202869800e34a98a1a64650d3001c68719434900d1a48050ce201c69000834680a1a30020d2201c6730083480071a40038d0e01c67c01434680d1a30038cf202867b00e33c80719fc050d0e02868600e3440071a1c068d0c02867a00e34280d1a00020d0202868000e33f80719bc020cdc01c67c00e33e80419f0020cfa03467c00e33d80419e8020cf201067818d33a8c519ec054cf402867900f33980a19b4038ce802867300e3360041a54c68d2a62869918e34c00419c4650d2001066f00e33700a19b4068cd801c69531a34900d19a0038d2a62869201434a98d1a64068d2e028668008348a4b1a34c54d2462069918f34b8c51a30638cfa31d67a18e33f8c51a6804ccee01d69800934b00219f4c68cee63466b18e34ca4b1a60c52d2062069749634b0ca5a38628cce01266800434398a1a1cc50d2a93469401a34aa4b1a51258d2662967031033480d19a0050cfe93469249634698a5a44c40ce232a68f18a34924b19fc652ce63146680043460c719f4668d2292c67318a3480049a38010cee33466b18e347a4b19a0628cec029667008b470021a1cc50d0e62867c31a3440cd1a20c68cf862868119a3400ca1a35258d1832a67a19434500699ac022cce00868731a33c8cd19ecc54cf462867918eb448039a2c010d1493468419a3448ca19fcc68d0e6346861943418061a14c68d103286874963408ca9a18652cf432868518a3420069a0801cccc0086833143410cd1a04650d0031c68149a34018a19fcc68cf631c67f31033e8c799e8638cfc02666f00f33b80459d8010cf862866e01433e8cd19f0638cf632a67a19433c8c799e0034cea00867719a33b0cd19d4038ce693466d01a33a24b19ccc40cd801e67200433718a59b4c40ce292c66f194b380c519bcc50cde63466e314336a4d19b0c50cd433466b194335a4d19a8650cd463466849a334a4b19a0c40cca02966700eb31802199d268ccc0346640143328ca1998068cca63466401433198a1988038cc40346620143308071984050cc203465c00832d80a1968038cb203465801432f80a1978068cc002866001a32f00d197c068cbc94065d01a32e80a1970068cb802865b01a32d00d1964068cb00346594a032c24d195c650cae33465519a32b0cd1955268ca832865419a32a18d194cc68ca693465201432880718c8020ca403465231a32880d1944c68c9863464700832818a1918020c989406503143228041940650c8201c64c1a03280ca1900038c7e01064e19a31e80a1934680c9e33463c01432724d18ec080c9a64063a01431c80d1934650c7003464c19431b8071930680c9601c63500e32500d1929268c9204064901a3248101920068c9063464401a32180a191d26ac7e92c6463153228ca991003ac8600864201a31980d18dc66ac8232964018eb1f8c518d0052c7c00863d49a31d8d018e4668c7893463b1a031c0cd18e8650c6e6286391a031c0cd18dcc80c6c32863531431a24d18ccc50c6403463231a3188c718c0668c6033463149a3180cd18c5268c6093462849a3138cd18bc650c5094062b19a313a5018acc68c5e93562a49631598a985d268c2e94061d19a3170101868c50c3a32862d02030980a18b8650c5a03461b02030d99018b5870c3663662c49ab1324b18ac654c343346191a030c99018a0c80c4633462a194311a4d189c680c52640623194314a4d1880638c52c4061e18e31418d1894668c4e31c6284a030f0cd189d280c3c63462419a31298d5898c40c4631e62549a3100c71895880c3c31c6244a031198d187c680c449406201a03108ca187cc50c4034061f62030f0ca1868c68c3a33461c02030980d1864638c3602861200e30e30e186c66cc34c3861931b30b9901860c80c30c4061831a30b98d185d280c2c33461502030a0101851280c2ac3861419b30980d1848080c2002861100e3091901840068c1e02860e014309b0e1848c6cc2032961118a3070049841880c1e93460e49a306a501834650c1893660b19430598d9828080c146206080083048c71824638c1234060919a30400d1820068c0401c60731a30318d1814668c06640604194b018c51808080c0492c5ff194300a501805258c0032a5fe19430018a17fc66cbfc3285fe1942ff18a17a4050bf89345e800e2fe2501774038bcc0105e50082fa98a1744050bf09345ef18e2e500717e1280be431c5cd00e2e700417d4668bd83285f318e2f60cd17ac650bd40285e40082e30041788068bf86405dd0142f0807177c038bbc01c5fd3202ee80d17f5280bb80345fd31a2ed81017f0c68bb40285fc3202fd80a17e8038bae0285d500e2ea00a174c050bea6345d101a2fc19017c8650b9a0285f418e2e80071738038bf26405f219a2e680d17e5280be23345cc01a2fc98d17c0680b960405f831a2f78ca1728050bf06405f71942fb00a17b4650b900285f561c2f798d57c8c52be86205ec194af98c517a8024be4c405f03202f898d17bd268be06405ef4a02f718d17b5268bd8c405eb49a2f524d1718038b880105c401a2f48101744068bce0285cf00e2f300a1738038bd2c385e849aaf0a4b1774c54bce3145e601b2f280a978c024bac0345c70142e200d1790050b8c01c5e301a2e280a1754050bc4c385da31aaee98a5784c40bc03145df01b2ef0079748024bbac405db3202ee18d1769268bb66405da4a02ec98d1760038bae9345d649a2ea98a1751268ba63285d249a2e300a1745870b946355cd314ae8188173c628b9c0365c50092e6b10172cc80b986345ca49a2e59901729280b926345c849a2e3a4d1718c50b8a9345c400e2e20071710668b866355c23102e1b0e1709870b82c385c061c2df81016fc020b7e02a5bf0202df18d16f8c80b7c92c5bd31a2deb0e16ed268b789405bc4962ddb0e16d5880ade04056201a2db24d1574050b6c93456d0142d40d01580068b4432854800e2dab1016e8680ab60285ba61c2dca4d567d258a9e0105b819a2dc30e1698c40b2831e5b701b2db80716d5268b5a03455e0142db18d1574038b6633455c0142db18a16c4650b6c63456d00e2d10c716c0038b6a9405af1a02ad80d16d5870a8c01c59c61c2da24d96cd258b5e62a5ac0152ab8071674c50aac01057d314abc98a16c8c40b5c31e5ab00f2aa80416c4668aa801057d4a02a980416d1870b3a63657931a2c90cd94b4020b66c385b231aacd988168866ca7801059a3102d88ca564863cb443145b001b2d500496bd870b5c9355994962a780716b5280ab66345ac0202d6b0e15b466ca8c31c56d1942d500a16b1870b569355984962d500d953c038b2e6345a90142cba4d1530038b2cc385a949b2a5988153066cb50c385a249b2c68cd55d8628a7802858d4a029f80d15fd26aaea92c50d00e2d3a4d1694638b4ec3859418ead30c5169406cb48c385a049b2cf18d5670c40ad203653e0142d198d14f4038b48c385a231b2c08cd566c628a7801c5a3314ad1188164863ab343145a101b2b40079681870b0063559f3102860041674650a7601c57d1a029d0071679870b2463659d19b2bc8cd14b4038b38c3859b3102cd0cd966463cb3001e5390082cb98a14d4068b2e6345340142cb00a1654c68a6204058a1a029800a1628c80b2a63452f0142ca24d1624668b289345831a02c10ca14b8068b26c3859249b2c88cd9618668a5a02858831a2960101640668a5604058f31b2c318d163863aa5402858d31a2940101601268a1601058919a2c6190149c068a4c0345250202c58cd1490050b0a64052301a2c50ca1488068b129355884962c18ca961c652b0c32858518a29080d160c668a3e02858419428f007160d280b0462851d01a2c09901470050b0094057f49a28500415e8650a3601c5814962c018a95f4654af232856601528d00715fd268afc63456501a28c80a15f4680af832857b00e2bd0cd95e4668af032a57700e2bb24d1450080aeac4057049a28480415d5880ac804051301a2ba18a15d0c50a2402857361c2b924b15c4c6cae062a5630152888071440068adec3856d49b2a30ca1520680adcc4055b3142b601015b9870ada63654618e2b698a15a8050ad8c3856b49aab3a4b15a866ca9e010565314ab21881434068ad2c3856831b2b30cd559c628a1801c56631428580d1598c80aca63450a0142b2250158cc50a1203456261c2aea4d9528652a8c32856118a2a40d01581870abe31453c0142a18c5157926aab892c55b3152ad188155c068aba6285540142af30e1574c6ca9431d54618e2ac8c51571870ab031453c00e2a900a1528c68aa003455b61c2a30ca153c050ab4c3855918eaac0c51538038aae92c556315aaa98a54e4c40aa832b55318fa968c794f0628aa402b55100faa8004d53c024a9c00854b01a299b0e153526ca9863654b18a2a5310143c080a9493454901a2a324d1520c6aa1a03454761c2a318a1514050a880285436202a0a4d1501268a060405436202810101404068a84c38541314aa018814000509fe04053c49a2940cd54fc652a2831450300429898d5464c52a2662052618f28780d5434068a0400851f19aa970ca547863aa2431450800ea8080214f9258a7a62b53c31029d8cad468652a7431f52d18ea9c8c514e0056a1c01f50c00f29b804d4d8010a6a635534314a9998814c8628a62c4053049a29318d1488668a5e32852e49aa96a4d14b1258a5663552119a28e8ca94a8650a5201a506008a7f00214a1870a4e92c52631b29298d547cc54a4862951a314291988148866ca4233450b01b29000694140229fa00851f4a028f18a1474668a3892c51b31b28d18d1464c54a3032a51719428500a9458022a2a00851461c289a4d9448c52a2262851031028480d93ec010a1ec4050e49a286a4d1430c50a1632950a18ea848c51420c50a0e9345061a02828cd1410650a06c3850249b28098a5400c509fe6204fe01aa7e80a53f003a9f60084fa4a027c8cd13e92589f032a4f931a27c18a13dc0509ee6344f700e27b8cd13d40389ec3344f54a027981013c80689e83404f432027a19013cc0209e60404f200e2790d013c40809e20104f101a27801013c00209e00404ef49a277a4b12dc0389dc0284ee01a27600d13b46809da3344ec1a02758d013a40509d40344eb19a26d8c713a00509d43284e919a274010139c6689c80284e619a2738d013986509ca0404e301427280d13906809c60344e21a0260007138866897e01c4d218e25c00713706389940404d41a026480d138468097c0344e01a025e80a12d80509be3404de19a26e80d13486509b80344db1a026c0d013686809ae3284bc01a26c8d012ec0509b494c4d949a25d01013612989ae9404d61a02698cd13540809900344d44a026381312d40689a69404b401a26301012e40689a43284b801426924d13140809660344d002625900d13100689a20404d0020268a50134009899e3344ce194267a50133926899a3404cc1a026580d13292989929404c702626281013180809880344c84a0263813131806898a04c4c401a26180d13086689820404c019a25f81012e005097c9404bd49a25d01312f12809769344ba02625ca5312e126896e3344b502625980d12d92989680404b201a25a81312d008096604c4b201a2588cd52c065295e3144ae49a2560d312b526895834c4ab31425501312a40689500344aa7a2254a5092a008494c64c4a73202528cd129d2809483344a67a2252a509290684946f444a26212509909281e8893ec4249e02124e01312640688d602849d1a024d80d12600508d401c49d4a024d00d12580388d201049c7a224da509268084932f444984a124b98d51f0c4092c042495620a4830e125126c9266364780082448d0524866a92232949018a239807123d26891a34c48b19a239010123926891a34c48a19a2460ca11c408091262848b1a62450d011c006891264c48819a23780a121cc508dc0344867a2242b1092100849063344820262418d31204080900040482020a4080a52000108fef4447e4a123e8cd51f06288f604247a194a3c8c511e00688ee94c47649a23681311d4c988e862846c02623998a11c86828e2335470194a378c751b86288da04146c004235bd111a92848d204246418e234310119cc808ca34046318e2343101198c808c431c46762023325011846988cac404611a62323d1118d8848c49424611a1230310117cc688c0c4c45e31a22fa5311792808ba01045d00e22e81011646688b8c4144961c22da4d916866c8b23284584a0a2ba4d50cd2588ac93542749622a8ca91352688a86344531a022901310940688986284371a622880d109005086e94c44b18e22800d10840388a6f444374a121a8c7113c06883401c4527a2228a50914008489e02844e19a226bd111312848963424351942221905128c6a89262044019a2240c7911126888c64c43f1a621d0c7111d89888c64c44531a21d8ca1111e9888663443e19a2210c7110529887a3404404a021f99050f8c5287a62043b18f21e25310ecc8087434c43919421c3d110dcc8486a32843601a20d00a10d526885e64143431aa1998810c989886064c43131a217a4d10c0c9885ec4c42e320216a5010b1e88856c4242a02121480d10a52688506354273102130c79095e8884894242331aa11188106c63c84204241a014210313107d88083204c41e4a020ea4d106008083894041b49a20b810106926883234141818a20b804904989882c328415194a0a0ca104de88824c384111a02088d0104065081ec4240e194206988103008081603440c01aa05802102926881233440a49a204a4d102126881094040731a1fe80d10186807f801c4061a01fd8071014c808063403ff18e202993100065080432840418e2008cd100cc828046294013102000c79000c687fe34c3fe1941febd10ff06847f60423fa3261fd30e0fe06987e40283f93141f880a0fe18707e00103f731a9f98cd0fd8c827ea6293f43101f98d00fc98727e2c383f001b1f48c70fbcc847d86343ea19a1f40c70fb9e887da9423ec49a1f58d08f9c6807d49343e71a01f4b0e0fa126c7ce3363e64a61cf8cd0f94c6873c34c3e67a21f29908f9068473c64c3e419a1f198d0e646807c43343b61941e824d0f846987b634039301a1ef0cd0ed06507ba3343d81941c88070f85e887c0c413c361c1efa4d8f78c847ba3423dc19b1c80070f6de887b49413d949a9d924b0ed0c847b03423a918e1bf0070f5c68073a3283d601a1eb8cd0f540687ac04c3d50201ba80a0f4526872e3283d47a21e9a508f486847a29343961a61d50cd0f41e8879e6353ce3101d48ca0f2803c79a34039d19a1e63100e8c6987383403cb49a1d10d00e6c6687949343a10201cd00d0e546807923343c81941c60070f1d26878e9343b91941c500d0f19e8878a9423bd3209e218d4f0cc407843423c118f1c480a0e20080780c403be3201df98d0e1c09877a9343be3261c30100ef52987786403bb18e1c280d0ee92687080403b93141c100d0ee126876e3283810201db24d0ed92687543343a01941bf80d0ed5e887689423ad3209d998d4ec8c407623423a91941bf00a0ea06806fa0403b06201d71900ebcc6874e34c37c0261d6a4d0eb8c9874c34037b0201d6a530eb0c8074a33437a01a1d5a4d0e906806f20403aa49a9d4a4d0ea125874e6413a631a9d298a4e90c407463413a218a1d08048e80c506ee0343993141cfbd10e78c8473a33437501a1cea4b0e70c827366203961951cd0078e546386e60283993141cb0ca0e546386e20283993201cc0cd0e5cc6872c94c3951a01ca0070e306506e204c38a0201bf80d0e4de887246203911a11c58c78e400686fc02838f0261c70100dd406871a9343830261bc0100dd00687186283820201bb80d0dcc0506e001c38b49a1c00130dd80806e403438a49a9c4a4d0e2125870e64138631a9c298a4e10c407063143820151c08078e000246fe93537e49a1bea4b0df0c826f663537a3149bc9880de06286ee02a3760091baa4b0dd0c406e232a3730151b90078dc52986e001c36f49a1ae00a0d6c0386dc31c3590081b7bd10db86846ba34036b3141b68d08da46806d234036c4a09b2a4b0d9066a6c231d35d18e1b00c50dad8706d433736919b1b40ca4d9c6286cc6413653101b224d4d8d2686c492c3570151b098a0d580386c062935f3141af1880d5403c6ba31c3540081ae8d00d686386b001c3530081ae3d10d6c6846b43363590211aa0100d60c846ae0353560089aa0040d540106a834035301b1a724d0d30c986963343524a61a89900d40c806a4c3834f1941a8b0e4d4187069e33634e7a21a68ca0d31e886969423473141a530e4d258706906363473141a28070d1805068a31c3447a21a1b108d092846629342e301a16c00a0cfde985c404c2d70201a0bd10d0128463e3342d6014198b100cfd28258c01c33e7a2198a4d0cf466859c01c2d502018e8d00b1405067893431c1a61738ca0c6c6685cc31c33a18e18d00d0b90020678f4433b19419d0108ce588266ec3833249b1980d00c9806c5a802833849a19b1900cb46685a601c3397a219c2508cd4c846626283250141690070cdde8866864232a1941688070cd8c6a66a6293343101948ca0ccc08464801e3327a219898d0ca066859c02833061c197a4dccb926a62092c32d31b99618accacc5465462032919b1940c78c9c06c64601e2cc00819380a0c99e8864a6343241a11670ca0c8c068618f443226211909908c8005059692c32002018fa4d0c0866a63c3292ee18a15e0100c7588062893430131a97a18a4bb4c4056001031d6201859904bc4c525d86202fe18f16e8100aec068638f4431b4a118c98a0c2066a6003292eb18a18d0108c64c505f034130719a97b8c74ba86285740282a800e18c30e0c5d26e62c92c31531b18a18a8c4c66e5e43353121959888ca4c4062861e0362dc01515c8070c38c8261a62930c31015c00d0c2d8986149342fe31a17d0cd0c2465056e0403084a0983a4d4c1926860a92c30431a97c8cd0bd86546063282b60201813d10c058846009352ff49617f1908bf4c825f062a2fc31497918a0becc405f43422f91a016d8108ad40685f094c2f731417b0d00ad00685eac382f449b1799908bc8c805e26362f019b1778cd0b6806c5660282ee7a2176b108bb12845d66352ea31497498a0ba0c405b20422b201a1728c70ab003854e0102e77a21730d08b9466c5c80422e349a17118d4b1868058a3342dd020170bd10b812685be6422ce18e16f00d0b752805b86282db19496d0c74b646285600342d562016c24d0b5cc6a5923412c61a01610c50b592685823142bc02016ab100b2066a58a3342c018a15d8100b0c63a57e3142ba01a16a30e0b4cc6e5a46292d13101680cdcb3c63e59c31e2cd18a16600a0b2cc405940402c97a61643100b1d26856204c2c6620162a4d0b10c505600402c33141578100aac038584c412c161c16024d8afcc5257c6282bd3101568100aa803c578c382bb49b15d18a4ae4c505706202b719b95b0cd4ad465256831f2b318e9590c50ac406e5600362af00f957004cab40105586422ab0089550020aa405055031c2a70211531908a8cc6854af442a44a1151a4d0a8868454264229f31a1503104a7d28053c93529b49614e80a8a70c6a53662029a00f14cb130a4069851a34029600e14c2500a3c6805183342974a014b0d30a3808051603429532014a0d30a54c9852634029219a1488d00a50c825266352923149489880a4068251e31428e0091469904a30c4051601e28a18e1448130a200985143342870261448cd4a2062850e0122863101420c78a0c63850404c2854a01408130a112805063402800261410d04a0462850001227f18a13f8d309f80804fa04027e01493e80209ec0804f803427902013d80d49e803a4f200827832113a98d09dd8824ecc382754a013a0c709d06684e66402721a013881309c006844a02826f32613719009b46984d834026b02613501009a4c804d06342523141338d309980804ca034224014132193098cc684c434023f19413081309800684be64025331412f0d309746684b804022a01412da5609692804943582431a0118013088c0684b294c25849a1270d6090868047605822902012ba5609592984aa94024d1ac1248d309046804440342544a0129a4d091068047c33423a02c11a01309492804983582481a61200cd08bc0804a29582504a6127a4d09386b049a34c24c19a114010092d2804943582491a61240cd08e40b045c04c22101a123a56091929848a9342441a0113810090c6b048434c2411a01200cd08e00b046604c22d02011000d08fd26847c33422601a11ea5608f128047635823a1a011c81608e008046e9582364a611aa4d08d06804660402324a6118a5008c06b045e33422e02611681008b12b045694022a49a1148d308a00b044e04022601a112a5608912804463582221a0110813088006843e33421d18e10f18a086408043a62821c1a690d8d0486862843004021902010c00a085e4a042cc4e2151a710a010084c668424034211928108313883cc9c41c34020d31a106190082cc98414640209928104313881c69c40c0402050140f880708106804060341f500e10118a080469a4003411ff1948ff0c747f46283e40341f70200f800a07f0c983f66281fa1a68fc8ca47e06283ee0401f63260fa98a07d06823e63141f20260f899307c00803ca3281e300e0f50d307906503df2501ee7a70f6b1387b0c9c3d634e1ea18e0f4b1347a18823cec381e631b0f28d307906383c401c1e31a60f100a0784c683c03401df19a0ef01007740683b92501db6270eb18a076869c3b23341d80200e180a075d2803ac9341d01a60e68d007552983a864d1d33208e918a4744c403a03401cf18f0e724d073468038a04c1bf0200e6250072cc9a3946411c93148e4188071d29838c9341c50260e2250070d26838464d1c13100e00c786fc08037c0341be01a0debd146f1e883769421ba1a08dc8cd46e063a36e3141b401a0db0d046d46283680341b37a20d931086c52843603421af4a08d724d46b52583586401ab31a0d500d06a52983509341a749a0d30ca0694c503480281a33140d14940684c9c34034e1970140cd8d3066468033e64d19e31a8ce98a4670c4033633419a18f0cc8cd066009832c0341980260cba53065808032a0341950140ca3d1464de883243421917a28c83d1063c68431401c18e1a08c68ca463063a3163141890140c519006240683083401887a20c3b108618c8430a34218418e0bfa4d05d0c982d234c15f1a00aa8cd053c6503072501824a70c0990060069c2a832817f49a0b919305c0c682d46281501ac0b40d3057868029603417e9280bea5385f0c9c2de62817b1a00bd0cd05280502f26581783200bb8d605d86982a63341750200ba25045cd2802e49351714960a70ca85c126a2de93416e4960b699345b0c402ae34015219a0a68ca85ac03c2d46281611a60ab0d0054465029831c14701a0b4a5045a126a2ce9341664960b29934590c6a2c66291623100b08ca858063c28a04015f4a08af24d45752682b892c15b3268ad18d4564c522b06201571a00ab0ca85100802aa93515449a0a9a4b0540c542a43341511950a180d05412b029e63414e1a60a68cd053063828403414b49a8a524d05252582906201471950a30c7851409828804014301a0a100a85064a028094e13e31409f8d384cc69826001c13e31409c8ca04c863827af4413c32109d8d084e063827433413931489c18a04dcc4026c34113518f8998c784d062825e01e1334a60990c704b802026264e13019409780a04b802025b25012c4a709398a0494680256f4512a7a209499084a066824e6281231a00908c7048003824c34c12531a89218d048cc5224462011f00f0908c7047802024031c11f02008f0040469e98230c4c11d49a08e18d43e00981e804011b49a0838d303cc080234f4c11762008ca4d04186981da01c1187a608bb1004146981ee0400f201a08b494045529c2266281041a007c8c7045009c2266281031a007880a03a0038224f441114a188824d443d25821c64210d3150860cd042c08421402a0f000e0848d3042006820ef44106621082a508410c6a20662910231408098804006861fe3410fe19487e8c7c3f063a1f63140f502107500d039c03c1f464e0f919407480a03980201f0f4c0f74a007b18a03b46681ea04c0f4620879b0e03c926c1e26290f031407798803b866e1da3360ec18f8758c503a80801d201e0e818e07381003980201caf440e462107199083886841c2c410e061c06f98d8378c801ba6340cd01406e253036d2801b464d0d93100698d003486681b001e0ce02606480d035cc9a1ac6350d531486a188034c6801a43340d131a868188033c63c19c04c0cd4a0066190432cc4019431e0c90260640d0431c62a18c3140c519a062190030408017a0280c31948610c503040801803350bf18e85f0c502f4080178c410bb61c05d18d82e4c6a1706200b718f05b25902d52b016894c0b34a005924d02c4cc81606580af32605719002b4c681583640ab1ac0550d302a46801503340a703205301602940981480400a301a05118a028469814034009f19a04f0ca027409813865809b32004d18d02646b013034c09702604b1960254c501283580931a6049013024408012003408f0140471960234c5011835808b1a00450cd022405011094c08749a04319002146b010834c0831a0041016020408010033407f02003f18a01f46980f834007b01a03d0d301e46680f094c07749a03b19601d4c980e804c0733140390d001c46980e034006f02003718a01b40800d864c06b4ac03518d01a46b00d034c06719a03301601940680c83280630200311930184c980c034c05f1a002f00a0174c500b834c05b01402d25041652800b093505749a02b24b0154cb00a86400533150290d601446980a033404f1950270100134c6a09862904b314025188012466809031e04700f02318d4114c680886290433100210d3010463c08001e03f7a681f3d100f588407894203b31a81d18a40e4c500706200371a601b0c780d408406803403300f01919300c469806034002f4a601719600b4c8005835802b1a60150cd00a40980500340271a60130cd00940980486400231a60110d3008408004002801f1a000f00a00743fe0381fe01b0fe80d07ec0643ee0301ef0170f700b07b40543d60281e70130ef80907780443ba0201db00f0eb80706fc03437c0181bd00b0dd80506dc0242fe01017e0070be80305ec0142ee0080ff00307f00103f40041f60000f7 17 5 13 11 1 6
def s83Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 0x19468300d67b19467931466549a63c19463919a63731462131a61f01a61631a5ef31a5da31a5ca013556496550314d5049654f194d4f496547496546314d4649653d49653a00953a49653700453749652e19552e00452b49a52a19452a194523496522194d2218a52200d52231452119a52149a51e31451e31051b01351b19a51918e51919551819451818f51800d51819a51719a51600e51649651231051200451249650d18a50d31a50b31450b49a50a31450a49a50731a50549650131050149a4ff01a4fe31a4fd0144fd3144fc0144e901a4e401a4cc01a4c94a04c80144c20144c001a4bf01a4be4a04bb49a4bb19a4b119a4ae49a4ad31a4a549a4a231a49b31a49719449219a48f49a48e19448b1a048900e48949a48502048231a47c49ac7931547919547900ec7900447901a477194c7418ec7418a47400447449a47349a4721a04721944721a047119a47132047019447031446f49a46e31446d31a46a49a46349a46249ac5a19445361c45049ac4f19544f19444a6204464a04444a044331044162043f4a043e31a43d4a043c19443c1a043b62043a19443a19a43961c43719b43761c43631b43631a4314a042f19a42d61c42a19b42a61c41b31b41b18a41b62041a49a41949a41819441349b41131b40f31040d19a40001a3fc31a3f731a3f619a3f6194bf418a3f44963f14963ed3143ec19b3eb3143e831a3bf3203bd0143bd00e3bc31a3af3203ad1943ad0143ad61c3aa3103aa18a3aa6203a831a3a83203a74a03a631a3a649a3a56203a449a3a349a3a261c39149ab9118a39101b39101539101438d01a38c61c38a31038a18a38a01b38a00f38a62038831a3883203874a038631a38600e38649a38549a38431438349a38219438249a38161c37f31037f18a37f01b37f62037d31a37d32037c4a037b31a37b49a37a49a37931437849a37719a37161c36961c36861c36461c36002035449635061c34e49634961c34861c33e49ab3e61c33c00e33b31a33661c33261c32c61c32b31ab2b194b2a01b32a61c32949ab2961c32661c32449ab2401b32449b32161c32061c31a18a31a01b31a61c317314b1631031601b31661c31531031561c31219b31261c31131031119b31118f31100f31131a30e01430d31a30a49a30861c30749b30719b30719a30531b30418eb0431a30332030019a2fd1942fb49aafa4962fa194afa1942fa18a2fa1942f84a02f73142f74962f33152f349a2f231a2f21a02f11942f100e2f119b2f019a2f01952f000e2f049a2ef6202ed3142eb61c2ea4962ea31b2ea3152ea61c2e461c2e13142e061c2df49aadf19b2df61c2dd31b2dd18a2dd3202db31a2db4a02da3142da61c2d918a2d961c2d718a2d761c2d331b2d361c2d261c2cf61c2ce18eace18a2ce4962cd315acd314acd195acd18facd015acd00facd009acd0092cd0042cd49b2cb31b2cb18a2cb49a2c801a2c831aac761c2c53142c50142c50142c46202c161c2bf314abf3102bf194abd4962ba315aba3102ba195aba18faba18a2ba015aba009aba0042ba31aab9314ab93102b918a2b96202b849a2b81942b849aab749a2b74962b731aab71942b700d2b761c2b64962b631b2b631aab6314ab63102b619b2b619a2b600d2b64a02b53142b519a2b54962b431b2b431a2b43152b41952b41942b4008ab40042b461c2b349b2b3314ab33142b33102b36202b249a2b249a2b13142b1194ab118eab118a2b13142b049a2af1a02af19a2af1942af61c2ae49b2ae314aae3142ae3102ae01aaae014aae00eaae0042ae4962a431a2a33142a319a29b19a2984a029732029402028f1a028c01a28802028149627601a27119a26e1a026b19a26819426719a2660202661a026319426301a2621a026101a26119a25f1a025a1a02591a025719a25601a25501a2541a02534a624f49a24f4a624e4a024d1a024c02024c4a024b4a024a49a2454a023a0262394a023549a2351a02331a023201a2324a62314a02314a022f02622f01a22f02622e01a22e01a22d19a22c02022c19a22b02022b4a022a49a22a4a022949a2290262294a622849a22819a2264a622302622202022202622101a22119aa1e194a1e18a21e49a21d49a21c1a621c31421b7a22154a12150212154a02107a220f4a120f1a120f7a220e62120e32120e7a220c62120c02120c4a02087a22074a12070212077a22064a120631aa06021206620a0549b20531b20519aa03194a0318a20349a20249a2011a62011942011a62001a02003261ff19a1ff3141fe7a21fd6211fd0211fd1a61fa0209f80149f80041f87a21f74a11f719a9f718a1f70211f71949f618a1f601a1f64a61f549a1f53261f43141f43141f31a09f319a9f31949f318e9f318a1f30209f30041f37a21f24a11f20211f26201ee6201ed4a01ed6201ec7a21eb6211eb4a11eb1a11eb6261e94a61e74a01e70201e36209e149b1e119b1e11941e14a09e049a9e049a9de1951de31a1dd7a21da7a21d94a11d90211d90141d919a1d87a21d74a11d71a11d731a9d63101d618f1d66261d43261d431a1d47a61d331a1d318e1d34a61d24a01d13209d13149d13101d14a61d03201d01a61d01941d07a21cf3211cf01a1cf49a1ce31a9cd3101cd6261cc31a1cc3261cb6261ca3201ca4a01c97a21c76211c70211c749a1c631a9c53101c518f1c57a21c44a11c431a9c43101c40211c46261c36201c34a01c249a1c24a01c149a1c149a1c01a09c018a1c00091c01941be1949bd1941bd7a21bc61c1bc1a01ba1941ba6211b91941b93101b701a9b50041b549a1b249a1b14a01af31a1a31a01a132619f18e19e32099c31499c31019c31a19b1a619b19419b7a21981a119802119861c19331419161c19031a98f32098e31498e31018e1a018e61c98b61c18b01b18b3211887a21874a118749a1871a118749a18661c18549b18519b1857a218232118219a18131a18019a1807a217c62097c49b17c32117c1a117c19b17c7a217b4a097b49a97b1a117b19a1770261760201767a21744a11741a117449a1737a217031a9703101701a016f62016e49a16d49a16c19a16b19416b49a1697a21684a116831a9683101681a116818f16862016631a1663261654a616432016418e16449a16331416249a16119416149a15f7a215e4a115e31a95e31015e1a115e62015c31a15c32615b4a615a32015a49a15949a95849a15849615832095831a9583149583101581a095818a1580091583141577a215532115549615332095331015300f15332015019a15031a14f4a614e1a014d00e14d7a214b31014b1a114b01a14b02614a02014a49a14931414849a14749a94649a14649614632094631a94631494631014618a14601514600f14600914649a94549a14549614532094531a94531494531014518a14501514500914549614431014401514400f1444a614300e1437a213f1a113f1a113d4a093b61c13919b93919b13919493918a13932093831013849a93749a1374961373141363149353141353101351a01337a21311a113119b13102113132113001a9300089300041301a012f01b12f61c12a61c92961c12919b1297a21281941287a21264a112661c92561c12531b12531412401412118e1207a211e62111e4a111e7a211c4a111c4a091b7a211a19a11a7a21141941140211147a21114a11117a211031a90f31490f31010f02110f7a210e31a10e61c10d49b90d49a90d31b90d31590d31510d31010d19b10d18f10d01410c7a210b31a10b1a110b01a10b62110a32110a02010949a1081949086201067a21054a110502110531410461c10349b90349610331b10331510319b90319590319490318a10301b10332090231490231010262610149a1011941014a090049a90049a10049610031a9001941007a20ff6210ff49a8ff4960ff3210ff3208ff3148ff3100ff1a10ff1a00ff4a60fe3140fe1a00fe61c0fd49b0fd3210fd3200fd31b0fd19b0fd19a0fd7a20fc6210fc4a10fc31a8fc3148fc3140fc3100fc7a20fa1a10fa19b0fa0210fa49a0f931a8f97a20f749a0f73210f701a0f74a00f63140f61948f618e8f618a0f649a0f531a8f549a0f46200f361c0f131b8f13148f13100f119b8f118f8f118f0f118a0f10140f13100f00200f07a60ef6200ef49a0ef6200ee49a0ee3140ee3140ed6208ec61c0ec49b0ec3148ec3140ec3100ec61c0eb49b0eb3148eb3140eb3100eb19b8eb19a8eb1948eb18f8eb18e8eb18a0eb01b8eb01b0eb00f8eb0098eb0040eb3210ea0088ea0040ea0140e918e0e80210e73210e57a20e44a10e449a0e41a10e43210e26208e04a00e049a8de0150de31a8dc3100dc00f0dc6260db4a00da4a00d91a60d93260d73208d431a8d43148d43100d41a08d418a0d40090d43208d33100d300f0d319a0d019a8cf18a0cf0090cf3100ce4a00cc4a00cb1a00cb1a08ca18a0ca0090ca1a60c80148c20040c201a0c001a8be00e8be0040be3210bd6208bb61c0bb4a00bb19a0b83200b71a00b70260b701a0b73260b63200b61a60b61a00b60260b60200b63200b531a0b51a60b50200b501a0b53260b431a0b41a00b40260b401a0b43200b31a60b319a0b30200b34ac0b24a00b24a60b149a0b14ac0b04a60b04a00b04a00af49a0af4a00ae4ac0ad4a60ad49a0ad1ac0ad1a60ad19a0ad4a00ac1ac0ac1a60ac19a0ac4ac0ab4a60ab49a0ab1a00ab1ac0aa1a60aa1a00aa19a0aa49a0a919a0a94ac0a84a00a81ac0a81a00a802c0a80200a84ac0a74a60a749a0a71a00a70200a74a60a64a00a61ac0a619a0a60260a60200a64ac0a54a00a549a0a51a60a502c0a50200a501a0a54ac0a44a00a41ac0a41a00a40260a401a0a419a0a33140a23140a01a68a01a08a018a0a002009e01409e92809d62709d1a709d02009d19a09c01a09c92809b62709b32709b1a009b31a09a3200993260983200989280976270971a70970200970140971a009601a0963140951a68951a089519489518e89518a0953260933140931a689219489218a0920200923260913140911a089118a09102609132609002009092808d7a708d62708d32708d1a708d18e08d62688c62088c61c08c31b08c1a608b18e08b1a608a01408a31a0891a008919a08902008901a0899280886270881a708819a0880200884a008749a0874a60863268863208863148863100861a008618f08649a0851a00854a00843268843208843148843100844a608349a0830260834a008249a08232688231008218f08202008201a0807a287f7a207f4a107f1a087e19a87e18e87e18a07e1a087c18a07c01a07c7a207b62107b4a107b1a107b4a087a49a87a49607a32007931a07801a0784a607749a07649a07519407431407301406f31406e92806c32706c1a706c32686a31a86a31486a31006a19a06a18f06a19a0690260674a60660200660140647a28637a20631a10637a28627a20621a10621a086119486118e86118a06132005f01a05f7a205d62105d32105d1a105d18e05d92805a4a705a32005a1a705a49a0599280584a70583270581a005819a05832c0573200571ac0571a60570200574a08564a005649a85649605649a85549a05549605532685531005500f0553140544a085349a85349a05349605332685331a85331485331005319505318f0534a085249a85249a05249605232685231a8523148523100521a005219505249a85149a05149605119a0511950514ac05031a0501a605019a05018e05049a84f49a04f49604f31004f19504f18f04f02604f02004f01a04f01504f92804e4a704e1a704e31404d7a204c32104c1a104c19a04b31484a31404a31004a1a084a18f84a18a04a4a604918e0493270481940480140480080489280474a70477a28467a204632104619a0463140451a604431a84331a04331484331004318e04218e04102004100804149a04031a84049a03f7a603e49a03e7a603d62003d92803c4a703c02703c31403b7a203a4a183a49a83a49603a32103a31503a19a03a02103a01503a1a603901a0397a20386210384a103831a8383148383140383100381a18381a083819483818f83818e83818a0383270371940377a60364a003631403602603662083561c03549b03531483531403531003519b83519b03518f83518a03502003500f03518e0340200340080347a20326210323210321a103262083161c03131b03132003031a0304a602f4a002e32682e31002e00f02e32682c31a82c31482c31002c1a002c19a02b31a82a31002a18f02a02602a4a002932082931002918f0290260291a082718a82718a02719a02532002419482218a02202002219a82118e82118a02102002162082061c02031b02031a81f31001f18f01f4b201e4ac01e4a601e4a001e49a01e33201e32c01e32601e32001e31a01e1b201e1ac01e1a601e1a001e19a01e03201e02c01e02601e02001e01a01e31401d1a601d1a001d19a01d19401d02601d32c01c32001c31a01c1ac01c1a601c02601c32c01b31401b1ac01b1a601b02601b02001b01a01b01401b32c01a31401a1ac01a1a001a19a01a01401a4a601949a0193200191ac0191a60191a001902c01902001919a0180200183140171a60161a001601a0161a601519a0154a601449a01432c0143260140260143140131a00131a60121a00120200123140110200113260104ac00f31a00f1ac00f1a600f19a00f02c00f01a00f19400e02000e32600d32600c1a600c1a000c01400c31400b1a600b01400b4a080a4a000a49a80a49a00a49600a32c00a32000a31500a1ac00a1a600a19a00a19500a02000a31a80931480931400931000919a00918f00900f00931a80831a0083148083100081a600818f00800f0087a68077a20076210074a100731a8073148073140073100071a600718f00702100701a00700f0073260061a60061a00064a600532c0053200051ac0051a600519a00502600501a0051a600419a0040260043200031a60031a60020200020140021a00010140010ff8000ff0000fe8000fd8000fb8000f78000f70000f68000f58000f38000ef8000ef0000ee8000ed8000eb8000df8000df0000de8000dd8000db8000bf8000bf0000be8000bd8000bb80007f80007f00007e80007d80007b800 i
def s83Tags := dagTraceTags s83Mask 40 (dagTagBases s83StockWords 0x4020100804080402010021108844228442211088128944a2510e070381c00180c06030804020100870381c0e07 0x25252121209090909292020a0a0808484040404100000404040606020000c1c1c1c1c030383c3c3c0800000203 40) 9 s83Data
def s83States := dagTrace s83Mask s83StockWords 9 s83Data
def s83MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s83Moves := dagMoves s83MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Autos : DagMovesOK s83Mask s83Goal 25 s83Moves := dagMovesOfCheck (by decide +kernel)
def s83Check := dagCheckNode s83Mask s83Goal s83Chart (dagKnownCloses s83Goal s83Cuts) 1704 s83States s83Moves s83Links s83Sample s83Tags
def s83RootAt (token : Nat) : Bool :=
  let s := rootState s83StockWords 9 token
  !dagAllowedRoot s83Witnesses s.2.1 || dagLocal s83Mask s83Goal s83Chart (dagKnownCloses s83Goal s83Cuts) s ||
  dagRef 1704 s83States s83Moves s83Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock0 : treeBlock 0 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock64 : treeBlock 64 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock128 : treeBlock 128 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock192 : treeBlock 192 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock256 : treeBlock 256 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock320 : treeBlock 320 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock384 : treeBlock 384 64 s83RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83RootBlock448 : treeBlock 448 64 s83RootAt = true := by decide +kernel
theorem s83Roots : dagCheckRoots s83Mask s83Goal s83Chart (dagKnownCloses s83Goal s83Cuts) s83Witnesses (dagRef 1704 s83States s83Moves s83Links 0) s83StockWords 9 = true := (@treeBlock_merge 0 256 256 s83RootAt (@treeBlock_merge 0 128 128 s83RootAt (@treeBlock_merge 0 64 64 s83RootAt s83RootBlock0 s83RootBlock64) (@treeBlock_merge 128 64 64 s83RootAt s83RootBlock128 s83RootBlock192)) (@treeBlock_merge 256 128 128 s83RootAt (@treeBlock_merge 256 64 64 s83RootAt s83RootBlock256 s83RootBlock320) (@treeBlock_merge 384 64 64 s83RootAt s83RootBlock384 s83RootBlock448)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block0 : treeBlock 0 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block16 : treeBlock 16 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block32 : treeBlock 32 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block48 : treeBlock 48 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block64 : treeBlock 64 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block80 : treeBlock 80 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block96 : treeBlock 96 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block112 : treeBlock 112 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block128 : treeBlock 128 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block144 : treeBlock 144 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block160 : treeBlock 160 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block176 : treeBlock 176 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block192 : treeBlock 192 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block208 : treeBlock 208 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block224 : treeBlock 224 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block240 : treeBlock 240 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block256 : treeBlock 256 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block272 : treeBlock 272 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block288 : treeBlock 288 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block304 : treeBlock 304 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block320 : treeBlock 320 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block336 : treeBlock 336 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block352 : treeBlock 352 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block368 : treeBlock 368 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block384 : treeBlock 384 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block400 : treeBlock 400 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block416 : treeBlock 416 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block432 : treeBlock 432 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block448 : treeBlock 448 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block464 : treeBlock 464 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block480 : treeBlock 480 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block496 : treeBlock 496 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block512 : treeBlock 512 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block528 : treeBlock 528 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block544 : treeBlock 544 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block560 : treeBlock 560 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block576 : treeBlock 576 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block592 : treeBlock 592 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block608 : treeBlock 608 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block624 : treeBlock 624 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block640 : treeBlock 640 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block656 : treeBlock 656 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block672 : treeBlock 672 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block688 : treeBlock 688 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block704 : treeBlock 704 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block720 : treeBlock 720 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block736 : treeBlock 736 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block752 : treeBlock 752 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block768 : treeBlock 768 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block784 : treeBlock 784 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block800 : treeBlock 800 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block816 : treeBlock 816 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block832 : treeBlock 832 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block848 : treeBlock 848 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block864 : treeBlock 864 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block880 : treeBlock 880 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block896 : treeBlock 896 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block912 : treeBlock 912 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block928 : treeBlock 928 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block944 : treeBlock 944 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block960 : treeBlock 960 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block976 : treeBlock 976 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block992 : treeBlock 992 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1008 : treeBlock 1008 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1024 : treeBlock 1024 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1040 : treeBlock 1040 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1056 : treeBlock 1056 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1072 : treeBlock 1072 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1088 : treeBlock 1088 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1104 : treeBlock 1104 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1120 : treeBlock 1120 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1136 : treeBlock 1136 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1152 : treeBlock 1152 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1168 : treeBlock 1168 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1184 : treeBlock 1184 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1200 : treeBlock 1200 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1216 : treeBlock 1216 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1232 : treeBlock 1232 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1248 : treeBlock 1248 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1264 : treeBlock 1264 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1280 : treeBlock 1280 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1296 : treeBlock 1296 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1312 : treeBlock 1312 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1328 : treeBlock 1328 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1344 : treeBlock 1344 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1360 : treeBlock 1360 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1376 : treeBlock 1376 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1392 : treeBlock 1392 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1408 : treeBlock 1408 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1424 : treeBlock 1424 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1440 : treeBlock 1440 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1456 : treeBlock 1456 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1472 : treeBlock 1472 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1488 : treeBlock 1488 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1504 : treeBlock 1504 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1520 : treeBlock 1520 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1536 : treeBlock 1536 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1552 : treeBlock 1552 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1568 : treeBlock 1568 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1584 : treeBlock 1584 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1600 : treeBlock 1600 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1616 : treeBlock 1616 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1632 : treeBlock 1632 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1648 : treeBlock 1648 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1664 : treeBlock 1664 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1680 : treeBlock 1680 16 s83Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Block1696 : treeBlock 1696 8 s83Check = true := by decide +kernel
theorem s83Blocks : treeBlock 0 1704 s83Check = true := (@treeBlock_merge 0 848 856 s83Check (@treeBlock_merge 0 416 432 s83Check (@treeBlock_merge 0 208 208 s83Check (@treeBlock_merge 0 96 112 s83Check (@treeBlock_merge 0 48 48 s83Check (@treeBlock_merge 0 16 32 s83Check s83Block0 (@treeBlock_merge 16 16 16 s83Check s83Block16 s83Block32)) (@treeBlock_merge 48 16 32 s83Check s83Block48 (@treeBlock_merge 64 16 16 s83Check s83Block64 s83Block80))) (@treeBlock_merge 96 48 64 s83Check (@treeBlock_merge 96 16 32 s83Check s83Block96 (@treeBlock_merge 112 16 16 s83Check s83Block112 s83Block128)) (@treeBlock_merge 144 32 32 s83Check (@treeBlock_merge 144 16 16 s83Check s83Block144 s83Block160) (@treeBlock_merge 176 16 16 s83Check s83Block176 s83Block192)))) (@treeBlock_merge 208 96 112 s83Check (@treeBlock_merge 208 48 48 s83Check (@treeBlock_merge 208 16 32 s83Check s83Block208 (@treeBlock_merge 224 16 16 s83Check s83Block224 s83Block240)) (@treeBlock_merge 256 16 32 s83Check s83Block256 (@treeBlock_merge 272 16 16 s83Check s83Block272 s83Block288))) (@treeBlock_merge 304 48 64 s83Check (@treeBlock_merge 304 16 32 s83Check s83Block304 (@treeBlock_merge 320 16 16 s83Check s83Block320 s83Block336)) (@treeBlock_merge 352 32 32 s83Check (@treeBlock_merge 352 16 16 s83Check s83Block352 s83Block368) (@treeBlock_merge 384 16 16 s83Check s83Block384 s83Block400))))) (@treeBlock_merge 416 208 224 s83Check (@treeBlock_merge 416 96 112 s83Check (@treeBlock_merge 416 48 48 s83Check (@treeBlock_merge 416 16 32 s83Check s83Block416 (@treeBlock_merge 432 16 16 s83Check s83Block432 s83Block448)) (@treeBlock_merge 464 16 32 s83Check s83Block464 (@treeBlock_merge 480 16 16 s83Check s83Block480 s83Block496))) (@treeBlock_merge 512 48 64 s83Check (@treeBlock_merge 512 16 32 s83Check s83Block512 (@treeBlock_merge 528 16 16 s83Check s83Block528 s83Block544)) (@treeBlock_merge 560 32 32 s83Check (@treeBlock_merge 560 16 16 s83Check s83Block560 s83Block576) (@treeBlock_merge 592 16 16 s83Check s83Block592 s83Block608)))) (@treeBlock_merge 624 112 112 s83Check (@treeBlock_merge 624 48 64 s83Check (@treeBlock_merge 624 16 32 s83Check s83Block624 (@treeBlock_merge 640 16 16 s83Check s83Block640 s83Block656)) (@treeBlock_merge 672 32 32 s83Check (@treeBlock_merge 672 16 16 s83Check s83Block672 s83Block688) (@treeBlock_merge 704 16 16 s83Check s83Block704 s83Block720))) (@treeBlock_merge 736 48 64 s83Check (@treeBlock_merge 736 16 32 s83Check s83Block736 (@treeBlock_merge 752 16 16 s83Check s83Block752 s83Block768)) (@treeBlock_merge 784 32 32 s83Check (@treeBlock_merge 784 16 16 s83Check s83Block784 s83Block800) (@treeBlock_merge 816 16 16 s83Check s83Block816 s83Block832)))))) (@treeBlock_merge 848 432 424 s83Check (@treeBlock_merge 848 208 224 s83Check (@treeBlock_merge 848 96 112 s83Check (@treeBlock_merge 848 48 48 s83Check (@treeBlock_merge 848 16 32 s83Check s83Block848 (@treeBlock_merge 864 16 16 s83Check s83Block864 s83Block880)) (@treeBlock_merge 896 16 32 s83Check s83Block896 (@treeBlock_merge 912 16 16 s83Check s83Block912 s83Block928))) (@treeBlock_merge 944 48 64 s83Check (@treeBlock_merge 944 16 32 s83Check s83Block944 (@treeBlock_merge 960 16 16 s83Check s83Block960 s83Block976)) (@treeBlock_merge 992 32 32 s83Check (@treeBlock_merge 992 16 16 s83Check s83Block992 s83Block1008) (@treeBlock_merge 1024 16 16 s83Check s83Block1024 s83Block1040)))) (@treeBlock_merge 1056 112 112 s83Check (@treeBlock_merge 1056 48 64 s83Check (@treeBlock_merge 1056 16 32 s83Check s83Block1056 (@treeBlock_merge 1072 16 16 s83Check s83Block1072 s83Block1088)) (@treeBlock_merge 1104 32 32 s83Check (@treeBlock_merge 1104 16 16 s83Check s83Block1104 s83Block1120) (@treeBlock_merge 1136 16 16 s83Check s83Block1136 s83Block1152))) (@treeBlock_merge 1168 48 64 s83Check (@treeBlock_merge 1168 16 32 s83Check s83Block1168 (@treeBlock_merge 1184 16 16 s83Check s83Block1184 s83Block1200)) (@treeBlock_merge 1216 32 32 s83Check (@treeBlock_merge 1216 16 16 s83Check s83Block1216 s83Block1232) (@treeBlock_merge 1248 16 16 s83Check s83Block1248 s83Block1264))))) (@treeBlock_merge 1280 208 216 s83Check (@treeBlock_merge 1280 96 112 s83Check (@treeBlock_merge 1280 48 48 s83Check (@treeBlock_merge 1280 16 32 s83Check s83Block1280 (@treeBlock_merge 1296 16 16 s83Check s83Block1296 s83Block1312)) (@treeBlock_merge 1328 16 32 s83Check s83Block1328 (@treeBlock_merge 1344 16 16 s83Check s83Block1344 s83Block1360))) (@treeBlock_merge 1376 48 64 s83Check (@treeBlock_merge 1376 16 32 s83Check s83Block1376 (@treeBlock_merge 1392 16 16 s83Check s83Block1392 s83Block1408)) (@treeBlock_merge 1424 32 32 s83Check (@treeBlock_merge 1424 16 16 s83Check s83Block1424 s83Block1440) (@treeBlock_merge 1456 16 16 s83Check s83Block1456 s83Block1472)))) (@treeBlock_merge 1488 112 104 s83Check (@treeBlock_merge 1488 48 64 s83Check (@treeBlock_merge 1488 16 32 s83Check s83Block1488 (@treeBlock_merge 1504 16 16 s83Check s83Block1504 s83Block1520)) (@treeBlock_merge 1536 32 32 s83Check (@treeBlock_merge 1536 16 16 s83Check s83Block1536 s83Block1552) (@treeBlock_merge 1568 16 16 s83Check s83Block1568 s83Block1584))) (@treeBlock_merge 1600 48 56 s83Check (@treeBlock_merge 1600 16 32 s83Check s83Block1600 (@treeBlock_merge 1616 16 16 s83Check s83Block1616 s83Block1632)) (@treeBlock_merge 1648 32 24 s83Check (@treeBlock_merge 1648 16 16 s83Check s83Block1648 s83Block1664) (@treeBlock_merge 1680 16 8 s83Check s83Block1680 s83Block1696)))))))
theorem s83Known : Known s83Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s22Stock) s47Stock) s43Stock) s37Stock) s55Stock) s57Stock) s48Stock) s46Stock) s45Stock) s39Stock) s38Stock) s31Stock) s30Stock) s73Stock) s72Stock) s66Stock) s71Stock) s62Stock) s60Stock) s80Stock) s79Stock) s82Stock) s81Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83StockWords s83Goal 10 := by
  apply lowerDag _ _ _ _ s83Autos _ _ _ s83Known _ s83Roots s83Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s83StockWords; decide +kernel
  · decide +kernel
  · simp only [s83Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s84Mask : Nat := 0x1ff83ff
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84StockWords : List Nat := projectDAGStock s84Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 9]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84StockWords, 10, s84Goal)
def s84Cuts : List (Nat × List Nat × Nat × Nat) := [s59Fact, s60Fact, s61Fact, s67Fact, s68Fact, s69Fact, s75Fact, s77Fact, s76Fact, s78Fact, s32Fact, s33Fact, s36Fact, s50Fact, s51Fact, s52Fact, s53Fact, s54Fact, s56Fact, s22Fact, s24Fact, s28Fact]
def s84Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 6, 19, 20, 21, 23, 0, 0, 0, 0, 1, 3, 5, 7, 8, 9, 15, 16, 17, 18, 22, 24], rfl⟩
def s84Sample : (Nat × Nat) := (0xc05c2c15090502213080181e040480810000b05c2415088502013078181204040080e000905c2215080501e13048181004038080a000885c2015078501213040180e040280806000805c1e15048501013038180a04018080200, 40)
def s84Witnesses := unpackWitnesses s84StockWords []
def s84Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x36181b0c0d8606c3036181b0c0d8606c3036181b0c0d8606c3036181b0c0d8606c3036181b0a1d8506c2836141b0a0d8506c2836103b061d820ec0876003afe1d7e0ebe875f03af42d790ebb8b5d83aea1d740eb90b5c43ae01d6f0eb7075b43ad24d680eb3875983acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d6606b3035981acc0d650eb2075901ac80d630eb1835883ac40d610eb0075801abe1d5f06af8357c1abe0d5f06af8357c1abe0d5e0eaf035781abc0d5e06af035743ab81d5b0ead075643ab20d5906ac835641ab20d5906ac835641ab20d5906ac835641ab20d5906ac835603ab00d5806ab8755c1aae0d560eab035581aaa1d5506aa835503aa80d5406aa035501aa80d5406aa0354c3aa41d5206a8875441aa01d5006a80353c3a9e0d4f06a7075343a9a0d4c0ea58752c1a941d490ea4075201a8e1d4706a38351c1a8e0d460ea3035181a8c0d4606a2875103a880d4406a1875083a840d4206a0875041a820d4106a0835041a820d4106a0835041a820d4106a0835041a820d4106a0835041a820d4106a0835041a820d400ea0035001a800d4006a0035001a800d3f0e9f834f83a7c0d3d0e9e074f01a780d3b0e9d074e81a740d3a069c874e03a700d38069c034dc3a6c1d36069b034d81a6a1d35069a074cc3a660d330699834cc1a641d320699034c81a640d320698874c03a5e1d2f0697834bc1a5e0d2f0697834bc1a5c1d2d0e96834b03a580d2b0e95074a81a540d2a0695034a81a540d2a0694874a41a501d280694034a01a4e1d260e93034981a4c0d250e920748c3a460d2306918348c1a460d2306918348c1a460d2306918348c1a441d210e8f8b46c9a322d17168a8b44c5a222d0b36848b4203a100d070e828b40c5a041d001680033fc39fa2cfc0e7e033e859f21cf9067c073d099e23ceb36740f39859c82ce11e6f8b37459b62cd81e6b0b340d9984cca16638f304d97e2cbd165d0f2e0596e1cb60e5a872d039661cb306588b2c039600cb00657872b459581cac06550b2a4394e2ca60e530329819482ca30e518328c19460ca306508b27c593a2c9a1e4c0b25c392c1c94164987244591c3c8d0e4607228590e3c8516410f20438fe2c7f063f831f838fa1c7c0e3e031f018f42c790e3c831e038ee1c77063b831dc18ee0c77063b831d838ec0c76063b031d818ec0c741639871cc18e41c710e370f1b818d82c6a16331319438c81c6216308718418be2c5d162e0716c38ac5c550e290f138989a1c4926238b118388a1c4506220710c38841c410e1f0f0ec78703c351e190f0c438585c2b0e140f09098461c220e1087070b8323c142e088f044181a4c0c0e039701078061c01160006ffc37f45bf71dfa0efc477e01bee15f58efac17d41be90df30ef9437c43be10df006f7097b04bd615e98ef44579c3bcb1de48af1c57883bc215e00aef477762bb915da16ec8575e3bad15d58aea457520ba715d116e7c77383b9c05cd86e60772c2b950dca82e4c57241b910dc70ee3437181b8b0dc48ae2037100b870dc116e0056f65b781dbc02ddc36ee0b760dba86dd036e80b7405ba02dd016e61b7115b806dbc36dc1b6d0db682db416d81b6a15b40ada016ce1b6705b382d9c16cc1b650db206d8c36c60b6305b182d8836c40b6205b086d8416be2b5e0dae0ad6476ac3b5415a88ed4036a00b5005a70ad3436981b4c05a586d2836940b4a05a502d2436920b4905a482d20368e1b4705a306d1056880b430da106d0436801b4005a002cf856782b36359b02cd816682b3215980acc016546b2a05938ec9456462b220d900ac80163e1b1f058e0ec7016342b1a058c86c6416320b19058c82c6416320b180d8c02c6016300b170d8b82c58362c0b16058a86c5036261b120d8886c3c561c1b0e058686c3036161b0a0d8502c2436101b08058386c1c160c1b050d8282c14160a0b05058206c1016061b020d8086c0035fe1afd157d8abe455ee2af41d790abc055dc2aeb1d7506ba055cc2ae415710ab7c75ba2ada1d6c0ab5095a61ad20d6886b40359e1acc1d6586b2835921ac715628ab0875821ac00d5f86af075761aba0d5d02ae0556c2ab50d590eac055600aae155496aa0354e1aa41d5186a88353e3a9d154e06a6475301a970d4a0ea4855221a900d468ea3035161a8a0d440aa1475081a8405410a9f4b4f81a7a153d029e054ec2a731d39069c054de1a6e0d358e9ac14d60a662d320a98c34c03a5f0d2f8297834b63a581d2a8e94c54a22a4f15259292834921a480d2386918348a1a402d1e8e8e8746e3a360d1a868d0345e5a2d15150e8a434501a270d128a88874421a200d0e8e86c54322a19050a9284c541e4a0d15058a820740a3a0315008a7fc53fa29fa1cfc867e033ec29f50cf98a7c453de29ed14f58a7a833ce39e324f08a770b3b239d80ceb8675833a259ce1ce49671c538839c30ce106708137c49bd0cdd0e6e8136a59b40cd90a6c4336019b004d8026c0136009b004d8026c0135a39ab14d40e698534a19a40cd20268c334609a304d1066881342199f14ce0e660932c29950cca066501326199114c806640131c298d0cc50e624330c398604c20a60c330609820cc08660412fa497c0cbd0a5e432ec39750cb98a5c452de296e0cb7025b052d6196a0cb40a59c32cc19650cb20658852bc495c14ac8e55c52ac195604aa8655412aa09540ca98654c12a419510ca78a5383296394914a30e5143286294304a08a5003280093f0c9e0e4e4726e29360c9a0a4c8525e392d14950e4a05250092614920a4885242191e1c8f02470523239161c8a0a4485224091014870a4305218090c048586420721009080481963fc91f648f62c77223b431d058e424708e37c51b838d91c6b0e348919e38cd1462a2300b17c28be045f022d9116448ad2c5416290913e589f044d9226c113038970c4a0e244711c388b1c440e2147104387f1c3f821f450f6287b043d821ec10ec587034332a18890b86852542696124908c3842241e960ec507228380c1b860b55052482714128a0903044281f1c0e8a068703028151c0a060485020280d1c068202c50141806240286010300617fe2bfaa5fb50fd437e433f08df70afaa77d21be4a5f148f7897b633d79de992f44479c33cc11e508f1887853bbf1dddceee2676e1bb511d90ceb697543ba985d406e927745239e25cd4ee5e672b239315c7cee3a2719238a91c350e0c7700337d19bd0cdde56ea2b738db80edb846d4436719b24ad8286c00b5f85aec8d6876b11b5615a910d3e569c1b4a21a4c2d24168f1b460da2c2d1226880b4385a182d0826811b3e919e86cf0267613398d9c06cda36673333059904cc4265e232e099608ca846511b2789924cc8c36450b22059084c80263d1b1d0d8d88c6826321318858c02c5e162d1315898a82c5216271313058942c44361c330d09854ac22460d23050d8014bfe15fd12fd897e06bec25f412f9857c44bdc35ec12f41179c2bc835e11aef8977c0bbc15dd0aed0d754aba435cd2ae4917148b76a5b532d8156b84b5825aa12d38d6944b4a05a502d2816886b44059f1acd916606b2c25950ac90d634ab0e658512c10d6042afe257e0abe095e46aee257702ba0d5c46ade256f02b7055b80ada156b12b5055a42ad015651ab0155746ab0555422a7955306a8e5541329e914e48a66653112961549caa46451e2a8d1144cea20350b2a81a140069f654f72279153b4a9d244e3326f9137069ac64d12a64a1305097854b822589d2b8695254a23a4e952686926748f22460d21108fe547b2239251a908c6745d322b1d140c89844482222110f4e86c74312a1599089283674153206a101cc80643ff21fe0cfcd27d493e149eca0f5c47ac13d509e988f4c07a223cf11e780f3c079e03c839e118ef4a76e63b131d4a0e88e736739629c894e30a70a737e39bb20dc4a6d6636629b018d64e6a6634e29a684d248690134709a304d104686134209a084cf486781337299b04cc886640330119784ca8a6467321118e90c5cc622630d218588c10e5fe52fb217d80be825f212f9017a90bd405e432f2017884bbc45de02ed117680bb405da02ed017680b8d45b872d159651cb09057672b721581caa4e544729d294b1ca2d6508727b49373498d64b2a24f5121b08e9245eb22b21102c86ca42e42122907108288410220040fd187e043e841f210f59c798a3be71d930e91c72ce38681bf20dd146bd635071a138cd1c6414314618810c30861422fa817b10bb905c8a2dc416a20b40858ca2be415d10ac90548e28eb140389ba44b92244c1175887a041541f6a0f05872ac361a1a840d400688c34401a010ce106700338019a10cb10658032c019600cb00658032c019600cb005bd02c0e15270a4284d2825c6128309118459821c810c1085083bb81a5c0c2805a382638114e07a802f70160c098c04a10240810100784001e 0x37b8668be0034dee0082f70ca37bc069bdc01c5ef0086f80c737c0651bde034df03142f780737b8c69be06285ef0146f824d17b8038bdc028def19a2f800d17bc039bdc01c5ee3142f700a17bc051bde92c5ef3106f70ca97b803cbde9345ee3142f724d37b0051bd4028dea00e6f580a17b4050bda01c5ed19a2f698a17b4c68bda9345ed31a2f698a17b4c68bd80345ec0082f60cd17b0038bd83285ea00e2f580717a8020bd40285eb0082f580a17ac020bd801c5eb0142f618a17b0c68bd86285ec3142f580a17acc50bd66285eb1942f58c717a8050bd40285ea3142f518a17a8650bd431c5e900e2f480d17a0068bd001c5e701a2f380a1798050bcc0345e30142f100d1794068bca0345e54a02f200a1790068bc40345e301a2f12501784638bc23345e131a2f098d1780080bc03345e01a02eea4d1775280bb0334dd20202ea98a1760651b9e0405be0146eb8cd1714038bae6405df0082ea8cd374c080ba8340dc50142ea190177c051ba6c385cf4966e298db75c654bbe0365c300e2ed0d016fc038bba6405de3202ef24d3768680bbcc405dc1942ee98d1775280bb631cdda3206ed1901770c68bb66285da1a02ec8041768680bb20405d531a2ec0cd373c080b7c0345d418e2eb80a16f4039b9ec385c84962e298a975c66cbac02a5c300e2eab0e1750c6cb86028dc51942e3810172c668b8a0285d249a2e78c7174c050b966345c60142e3a501738038b963285c501a2e918d1734650b880345d149a2e60d01741871b8a9365cf3102e58c7973806cb86028dbe4a02e6a4d1730c80b840405cb3142e080d36f5280b949345c00202e4b0e1714c52b906205c719b2e180a171803cb8ac405c00142e224d1708080b869345c23102e00079705268b806405be01a2de81016f4c80b7e31c5bf19a2df30e16f4c6cb789405bb3142dd18a16f0650b749405bb61c2dd24b16e0080b723405b70202dc99016e0c40b6e3145b73202db19016d0c68b6c628d7a0142da18a3624051b04628d930146c2007364cc69b14328d770086c400416d4c69af4034d7700e2da18d3624069b04628d840146c98073618039b1001cd8a3146c98cd3608c69b08034d9300e6c118d3628051b04c40d911a06ca8073618051b14628d9319a6c78d0363cc81b1e640d911a06ca0043644681b28040d8c0086c601034c5880b50634d1a1942d218d34fc651a84328d4d0146a880416b8c80b4e634d316202d999016cd871a506365a2008e9500216c8668b62640d3149a2d318a3468638b606345a5314698a5016bcc81a503285b218e2d824b16bcc54b6231d5a300ee9900234a0638b60c38d2d008eb580216bd871a503365a200ee95002349c021a6c628d1e18e69a807355c020b44328d2c0082d218a34fc638b52634d451942d498a3514639a8431cd4d00e6a8804352c651ada01cd4f0086a58c735c0039ac801059e18e6b800d35bc020b5cc38d2d014eb580216b4650b56c385aa49b2d60ca5680053a64008d283142d5b0e34b403bad60085aa61c69424d967c023a54008d2700e2d4a4d3514c50b52c38d4549b6a580a5678023ad8008d4b3146b800a3590038b50c38d1a49b68f00a5674023a380085a761c2ce0047474010b4c9355a54962cd807746c011a346285a661c68d18db47803ab34011d1c0042d2b0e1664023a3a008d1000868f18d3444020b48934d3f3142d230e34fd26da84029598008eaf0023508c51ac001cd500086a10cd3534069aa2010d4b19a6b6807353c021acc040d4b6206b3804352d269ae0034d640146b280a35a0069a84c40d610206aa0043554021a84934d600146a80043548021aac010d3631a68f0cd34d4069aae010d3631468f0ca34d4051aae0105a218e6960071678639ae0034d6f00e2cf8ca34b0050b3c328d7001a6b780a3479881ac2040d5900868f24d3444021ac0034d5800869b18d1674639a6a034d2d19a2ce0c7168cc80b36628d363142cd0c734d4051a5a32859918e69b18d1688668b46c38d2d3102d10c7b49c06da5801e59818e6a680d1678639ac8034d6f00e69b31035b8081a6c9345a119a2cf0ca35b4069a5ac40d660202d030e34b5258b3e32ad2701b69600a9678651ac8034d6f0142cfa501679269ace040d5a1a0689a4d1674651aae0345981946a880d1670651a26c40d53020689a4d166cc51a2662859a18e6ab80a1664639a26634d100082cc0c73544069a9e034d5a6206ad3101675280b30934d540206ac80d1671281aaa04059b61c2cd18a5664c41a20036d1100f2cc18a3540069ab001cd7101a2cb80475d0021aec01059731a2cba4d35d0069ae6040d7419a2c70ca1634680b1602859549a2c50071655280b0801c57b0142c70cd1634680b1a64058c19a2c78d0161c068b2a6405840142c30071658c80b080345964a02c90cd160c068b2c6345911a02c10101654c68b020285953202ca0ca164c050afe0285913202c918d1644c80b2063458f1a02c78d015ec068b1c63458d18e2c60ca1639870b1a33658c18e2c60cd1630c50b1863458b0202bd80d1624050af401c58b61c2c524d5619258b0862a58918a2c400495f8068af202857d0202bc00d1620068aee02858761c2c098d5610c52b0c62058518a2be0049611880b0464058331a2c0a4d1608c80b0294058031a2bfa4d15f9268afa63457c49a2bdb0e15e8628aee01257949a2bc18d15dd268aec0105750152ba00715d8068ae604057601a2b980415d4050aea02857400e2ba00415cc054ae60405723142b919015c4c50ae29345724a02b924b15c5870abe34055f19a29a010158c680a6803456319a2b72501584650adc63455319a2b71901584638ace3405700142b68d015c0038ac001055d19a2b30ca15b9268a6c03455c19a29a80a15b9268ab633454d0142ad0d01564668a6a01c56f0142960041560068ade01c5561a02b40ca15b8c50ace31c56d0142aa8cd1598638adc63455419a2a68071548050aca01056d31a2a68c71540068ac801055f19429a00a158c650ad602856331a2b198d15b0068a5401c55e00e2b600a15b0668ad603451d00e29a18d1470038ad6c385323102950cd94c0080ac6c4056361c2b1b101530080a5e03456849a2b324d159cc50a960345673202b500a1594638ace62854901a29700a1599268a5a03456901429600715a1870ace6295663102b280d959003ca5603456349a2b1a4d1588068a5402856231a29000d157d880a8604051f01a2afb0e156866cabec4056149a2ae0ca1478068aac62855d1942b0a4d156c650a840345613142b000a1548020a3a02855f49a2af00d1470050abe93455e49a2ae98d1570c68a2c02855b31a2a998a14f4050ab4c4055d31428a80a1569268ab863455b31429e00d1450050ab493455349a28980d154cc50a7602855919a2ab8071564c50ab00285110082ac00d155cc50a220345563202aa8cd1550668aa631c55100e2ab30e1554c40aa831e55201b2a8007954c638a9e01c5520142a88c71540068a9e01c54301a2a60101535268a8403453d0142a718a152c068a7602854e3202a500a1504038a9c62854901a2a6a4d14f0080a740345480142a724d1534c50a7003454700e2a000a1518068a7e04054502029f00d1510080a9693554c4962a498a951466aa883145494a02a518d1520c50a9693454a31a2a398a1525880a906345473142a32501515880a8894054249aaa1a4b14fc66aa7c31453c0152a098a14e8038a8493454131a29c0071501880a7ec4053e62029e25014f4c68a7893453a19a29c0c714ecc50a7433453931429c0cd14dc650a6004052001a29a310147c068a68c3853631b2988c5144c06ca68c4052f01a29b31014d5268a3c03451601429b24d14b8050a2a04052d01a29b31014d5268a2804053531428880d14b0038a6603451d01429a24d1470050a6893452a01429900a146c038a66c3852a31b2990c51468080a5004051001a2938071498068a4a04051901a298b101460068a62c4052401a287810148c050a4403451701429080d14b526aa6092c525004297a4b14b8c54a5003552400429725014b0c50a5c93552d49629618a949c03aa4600852b61c29524d94a4628a50c4052731429318d1495870a48936523314a911881484652a4092c51918a28a80a947926aa3e92c51a19aa8c0c51450054a3c93451100e28eb0e147126ca3662051a6202880071465870a309365173102878079455280a2894051349a28b18d1455258a2862a511195288004543c010a269345123142888cd1440668a1e64050e19a68680a137c039a160404dd00e2870d01404638a1a028d0d1a028680d1430669a0e04050c1a028580a142c080a143344f518e2848cd13cc639a1004050a1a02848ca1420080a0e028d0819428400d141c068a0c328cdd00e2830d0337c0389f23404fe1a027a0ca13e06689ee3404e401a26f00a1414080a083344f319428181014080809ba02850119a27180d3374050a003404fd19a27f81013a40689fc9404fd4a027781313b80989f83404f619427100d13ec6809f4340cdf01427ca5313e12689ee94c4e102027b25313a00809b80344ed02627601313d46809e63284f449a27000d13cd2689e43404f119a27801013c92989e29404ef02627681013b80989d80344f04a027781313b80689da0404ec01a2758cd13ad2989d40344e8020274a5013a00809ce3404e601a27281013912989c20404e001a271a5033752689c494ccdf49a27081013800809be3404dd19426f25313700689ba94c4dc02026d9931344c5199204c4da19a2680c7333c0689b6f444da4a126c18d1364c809ae3284d94a02690c71361e889ae9424d21a126b3d113558849a8f444d34a12691909345e889a09424cf314a64988133866899a04c4ce1a0266013132c09899a3414cc194a658c513286529923144c84a0263010131006898e6344c501a26180a131806a98a0084c419aa618c513098809826404c26202601901305880980940c8901a25fb1052cd87097c9364b949a25e98d12f068193c04c48f01a25c18a128c69997603448e014251a5312dc63897403448d00e25e3d1128d28494231ccb601a2448073279e8893cc38cbb4a125d98db2e866c96c31c4ba02165b00a3224068972f444b84a125b8d0928465096c0344b53202540d3123008195c01c4b53202538d3122c05094c34c48a01a24598d32b868094a04c4af320a5a18d52ccc4095e9344b13262560d012c989896264c4b031a2558d012bde9895c6344aa194256a5312a46689586414ab31aa5518a52a4c409503414a719aa530c51294024948f444a33212508ca12880689120284a149a2488103279e88940c4249f314a4f188126065093a31e49c02124a00d3239898936c40495194249813323d29893493449932624b8d0124809991294049849a24b988125463c922040c8d4a624b24d1254c8092004c49449a2499905248c4092204049000f247bd1123928491a0424890142460cd522c63a91431448949a242313120cc509103284823142438ca521865090af4448461c2408c7120d872904c3848131b24018811fc6288f604047f32023f0d311e80988fa34147c1a023c81011ec66a8f431547918a23c25091d92688ee94247649a23a25311cd2808c493447531a5c380d11d1e888e034245500edba807113c0237700084737a223924d51a92588cc62a46f1a123880a914c03b70c01c44e008ddc80211c06688de32846118e5c080711b9e888da342454014dba80a113402377000846c7a223598d5198c528d46204691a122980a6e180508d001e44c008ddc802119d8988ca64045b1a65de8102e940388ccc4c46532022d0d32ef80508c894c4591a65d500d118d29977c634ba51a022c0131189e888c234245100ea258046dc00108c064045f1a623019311786808ba33445c1a022f9905178c6a8ba62945c31022d8d0516866a8b231445201aa2c004aee80108ae041b900202280046e480108ac041baf00422b0d02e640817820404571a65c7007115c681768040b8d00822b0d32e280208aa64045331a22898a115189973204c4536262290d32f040988a434045018e5da0131144c517120104514a62280d02e380988a0334b8d0265c5013113cc8089c63444b3145c4807113529889894c44b4a65a41906c386816720413e5008d978021129e88892c42ac549a22418a50686508000353f70149f20046c9401088ef4444662121718a503c65088a0353f00149f18046ca4011690f4c444626217310110de8884a3344191941fb00a4f8802364c008b211a01f08046cb401158ac40b410209f70074f8002365c0084427a221ca50ab152688823343f200e9ef8046af00108706404183142200ca10f9882876c3843a49b21b990105cc5087e3293f50149ef0076aec01087a93443931421b0cd105863887cf4443d4a121e18dab14c5082a31c4320149fa0074f7402364a00843b7a221a8ca10506387e601d3dc008d9300210e9e88872642ac531a21a0cd0fc80527b6011abc00421c30e50dd87086c63743531021a0c790cc06e86201f3f1008d9200210cc66882631cab700e1ed00410c92807e46344311a02090c72afc0395e8010430620216a4d10acc8082262842f49a21618a10a866882031c4307a2217b1090b8c5481e31c42901a9f80074f6402365200842d7a221631090706508500353ec00e9ec0046ca0010856f4442a62120e0c7109c06a84c01d3ef008d9380210a526885062842719a2070c72cf805166001caeb0081f618a10986687f031cb3e02059b0072bd4021642c403eb01ad9580210952808160413ea01ad960022c8588084094041c49a2050104f9c02365400842461ca11b0e108926e84292c42031520f80dcff00567d201db2400420f3d1107588483862841b01a9fd80a4fa003b64e008a9600e5873100f58023608008b0e62020d250103d26880a0413fa01a9ea8046c140108329404040209ea0046c18010830c3941761c20b18dd054c5282862041301ba09007cf4c0235460084117a2208310903cc5081c0353f800e9e90046c0c011682f4c40d6262028d02d00099664040af10082058d31010681666040af20085a0bd3103188081434cb3400e57680410358808189344091a02018ca2cf8069660028aeb0082040d32bc002080e34040219459880a2bb002080c34c40119a59a80d2bcc020816f4440a621204a509020c6a80e62940631059f810ac5406880ac4140461c201a4d9008c52802620b0801b57700410018987dc6403fa1a05a00132ce00815ee0103ff6201f918a0ff86807f2328abf01457a0040fb0c507fa3343f819459f0102cd80515ea0103fc4a61fda500f9c66967e04cb3701a1fd3100fe52987f0934b0802657b0042ce5e987d634c3d618e59cbd30fdd8987e0c403ee3201ea8c72cc80996700403f66261f50d00f5063966604c3f57a21fa24d4fcd2587e462a3f119a1e98c72adc08557e02a3f049a1f618a0fbc6687a431cb3002059b00a0fb98807da94c3ec49a1f38d02cd00987d6c413ea61c1f4a500fa126c7ce336b1502059b80daa5805152c010a930081f2bd30f858807ac3343e618c1f2bd30f818807c894c3e34a01ea8cd2bc40995ee0403e24a61ea0cd2bc80987c2c4c3e06201efa530f612695da04c3de7a21eea4d4f712587b662a3d718e9e98c70f680855e802a3d949a1ec18a0f486395d6040af50141eba532bbc0995280283d64a09eaa4d4f512587a66403d23155770102bd805552601cb4c00e1e88d30f4069879e334b5401a1e898d4f40c4169c0343cf3105a70102d30051698010b4a0085a50070f2c03a7900113ce31a1e50074f1c02279c9343c90209e680d4f1802279264c3cd3201e20042da40516c401c3cc1a05b08070f30c816d001cb5f0081e5bd10f298847926423c51a65b00132d60020790f443c76211e31908f1463a788042b590205ac8040f0d2807283343b63141c98d30f0de8876c6423c21a11c80c70e4cc987843283b43141c70d00f046687323283c04a01df8d30eec6807100343b23141de0cd0e5c650780f443b23211dfbd10ef9882754c383bd49b1de1908e18038776f443973211ba8070e4865077434c3ba19a1dc80d0ebc6507700343b90261dc0100dc005076893439119a1c58ca0edde8876c9423b51a11c80ca0ed126871834c3b37a21d92508e3c6687463403b11a61d81900e7469876064039c1a61cd8d30e6809872c33438a1941d78d00eb926875c9343a319a1c000d0eb5e887589423a63209d598d4ea8c406fe0283a21a01bf0100ea588074e6403a831a1d08d30df409874c9343a73261d00d00df008074c94c3a53201cf8cd0dec06874893439e1a01bd0100e8d26a74492c3a13209d018d4e7cc5273c62039d1a09ce0cd4e6c62873401237801a1cca4d0e5866873293437601a1cc3d10e5d2846ea02839519a1ba0100e5926a72a92c37201a1c718a0e44668728f443933211c80ca0e486806e003439149a9c824d0e3d25871832a36e0141c718a0e306686d802838e3201c68ca0e2863871894c38b31a1c518a0e240386d804c3800201bb00d0e21e8870e62038118f1c300d0dd405070a04c3840201b800d0e0d2687046343790261b98100dbc0686f004037201a1b700a0dac0387029343770261b88100db406870093537f49a1bf24b0df4c826f863537b3149bd1880de46286f002a3770091bb24d4dd52686e892c37318a1b900a8dc40246e092c36f3101b60ca8db80546da01e36c4a61b58070da52686c402836a1a01b08070da8c806d031c35f0081b4bd10da06846ca3413671949b18c50d9d26a6cc33435d0151b298a8d986686c832a35c0151b2a530d906506b601c3633149ad0078d640206c031c35e00e1ac0040d89e886c234236019b1af8108d640806bc64235d0149ae0074d6c0226b201035a0041ac8d00d6006c6a89343533201a698d0d486506ae94c35631a1aa98d0d5d87069e31c35661c9aab0e0d3c66c6a8f4434e18e1a9bd10d4928469c62835161c9a830e0d3cc6c69c62834b00e1a6bd10d2802069404034c00e1a58c70d280206940403231a61880cd0b20080692f4c3466261878cd0ba809858e0403487a61748130b18080672c4134961c1a42504c386805fe3363477a61a2b130c8868061a3343416209a330e0cf0c6c5f43362c50201a2b0e0c846805f23363447a61a1b130c806805d004c2c401a19e3130d0928067693430c19a1808ca0b0c08066a93431f1a01858cd0bcc65067a93431e1a01850cd0c08650682c403424a019d24d0c246686003282e702018e8ca0bc0638682c4033431418e0cd0be06505cc04034049a19a1930cfc65061031c33e01a1988c70c6805060e01c2ec00819e3100cd0c506323342e402016100a0cf52685fa34c3181a016080d0cf1e98672c4033b4a019d24d0bf06985c60402c001a19cb100bec69862e33433849a17b0d00cdc65066c0342bf00e19abd10cd126a66692c3323151770cd0c546386620423300151960d00c1865064c03432f6201972500c1465065204032501a197b100cb52806563343041941973100cb528065433432802015e00a0cb1e8865694232a3211938108c90050652c4032832019380d0c0c03864cf4432562115da4b0af0c846480342a300e18f2504c6126a64692c2af020190b100c5d26a64492c32162018e24d4c8125863262a2da02015700d0c6529863663431631416c8100ab406863ef4431e61c18ea508c7126c63663631531418d0108b6006c632c4131861c18ba4d8c58c6c62a6282d701b15600a0a54038628f443136211892508c4408455603430a49a98824b0bf465454c03430e6201862504c2526a61e92c2fc1951698100a9406861cc4030d49617d8ca8c318806106282f618e1690100a90050616f4430a61c184a4d8c20c6c5dc31c30702116880d8c19e8860ac423044a11818108a8c0505fa94c30231a14f00d0bfd8805f894c2fa4a01809900c00c6859a04029d01a17fb100bed2985f29402fe1a41778c70a700385280102fd61c17e24d8becc6c5ec3362ee18e16600d8a6c0385260102fa62017ca500be0c5059604029a01417ba4d0bd86805ea0342f400e179bd10bc92585e262a2f01a11778cd8bb86685da32a2ec02117580a8b9d2825c69352ea49617498d4b786825b83142d301a16680a8b9926a5d092c2e431516e8cd4b6c6285b40402cb0151722530b94c685c46282d902016900a0b280385cec402e64a01729900b84c505b00342d10141648070b91e985c6c402e232017098a0b300985ae0342e07a616fa530b580805a00282de7a616eb130b5408059e0342dc7a616da530b5008059c0282da4a016c9904b60c6a5ae6292d631016a8cd4b506285a6c402d232096898a4b40c4059e3292ce18a1660078b3588059864c2cb3201650d00b246505829352c849615a8c50abc08054c03429e015162b100b0d2825809352c749616318d4ae46825683142a501a14e80a8b1588058892c2c231515c0d04acc62855c03429a015161b100b0929857e6282ad01a15200a0a64038584c412c161c16024d8afcc6c56e31d2b218a14d8100ab005057cf442bd62115e2508aecc405740342a301415cbd30ae18985540402a201a15b98a0aa406854202829800e15b18d0aa00805400342b57a215a3108acd2845646292b13101580ca4a9c06853e02829700f157b0e0ab926c55a6372ac3149559880aa806e55201f2a80049538020a9987054a9362a431b9519880a8866e54231f2a018a94f8c50a6c03c53cc3829d49b14e1908a6cc8053463629919b14c0044a5c01052604029600e14a8c70a4c0205280422930201491908a40c6852294229049a1479930a38c684e062828d1a05418130a3006848602828b3261451900a24698510340a7e0261438100a18c9850a34c28402014180d090805050464c28131a1400d009746504fe04c27e01a13e99309f0c684f634c27a19a521010290c0504f29582784a613ba5009d92684d43582641a61308d009706684ea9582631a61300d0096c66849a04c24702012080d09d12984e694027249a1348d3097c6804b433425702c138a5609b06b04a204c24c02012000d09c12b04d034c2621a012f0cd09580b04de95826e4a6136a4d09b068048c04026b4a01350d609a46984d033425502c12581308fc0684ce9582664a6132a4d09906b04c634c26219a12281009846b04c034c25f1a012f0cd09500b04a004c24a02011f00d09752684b835825b1a612d0d009100684b29582584a012b8d309586684aa058254020129a5609492994849342511a0128010093d29849c94024d1a61260d0092c0984940402494ac124250290d26848e34c24602c12281009100684869582424a01208d3090066847e04c23e01a11ec9408f189c47634023418e51901028cc06847525023962711c19388dc65046c64c23531a11a19308cc06846402822e02611480d08a00504623412301949178c508b809845a64022c31a1158d048a86284520342280141118ca089e4a044cf4e225627112193888c66844401c22201411098d088068043e334a0102010f00d08764a0438c4e21731410d8d388686684320402010141048d0080008043094021749a1058d0081409842c64121531a90a18808346983fe03421300f1092530844c9a42064120f314907188083466841893420b1a010181307f80804149402091a0500a53082126840e6412063101028d0081063c40604c2024a0100a4d08006803fe3341fe0200febd147f1e883f69421fa18e0fd18a07d80803f23351f818a8fb8c507d80803eaf441f46210f9a5087c8c683e06288bc01a0f8a5007c12683df2501ee3200f698d0794c503d834e1d8014c9e00a074c03a39c0119660040f5a5307786683ba04d1d701acb580d07340232ce0081ea4a60f499047a0c6a3ce6201e01a60ee013475806b2d80341e600f0e600465a00103ca94c1df1a00ed813651c0983a401d1cb008ca30020790c9a3c66351e23148f098807806803aa0351d1008cb4802077c6683b404d9720260ea00d65b40683a001196a0040ef0d0076409a39e0119590040ee9960770c983b66401da1ac0ec8d025c008128401c1d862c0eb9930758c803a46281d51ac0ea0d325c00b03a69581d231a0e88d6074069839e33494202c49f00407392b039a64c1cc3200e598d24f8038394f4c1c56200d90d306b0668332035190008c7b0020729e98388c401c94a60e4250071cc6a3563341a70268cf010466006a31e0118f70040e325306c46803543341a60268cb80d46380231f00081c56260e2310070d29836c9341b01a00d2813465003a31a0118f50040e13d14705e883809431bf49a8df24b06f4c543783341a918e0dd810c6e805632c01d18c008c7900206e64a0370f4e1b749a0db18a06d466835031c1b40208d980a465403a3160118f30040d931046c58703609361af3200d718d86800823360371930148d680763d00103589411ab49a8d524b06a4c8035062a19f0208cd00ac64403a3120118e50040d3bd34699e8834ac421a44a10d198d4688c523426201a01a60cf8cd24000851f20348dd0080cf3d306752b033894019431a0cd8d306686692000588fa01a46f004066589a330c4119761c0cb253065526c3286361931a00c48c723e40991f40368c40140c90cd064463918801c8c10080c8313463d88231cc3818d49b0c6193062cc6c31432918919446e813237806d18201c185020c8e010060c05231001d91a0040c2010460403a3000119140040c398d4618c4030a34c18419a48d80d060c68030031c91b02648900a060866830231c91200e487804060065121e01c17f7a20bf31085f4c842f80431750208bc00745d802325a00817b9280bd25385e469c2ea34c93001449200705e069926004c1773148bb0d324900992440101751a649100705c12682ca64015a31a0ac0d305386802903341421940ba49405cd29c2e46341711a70a38ca05c12682c664016031a0a18d6055c69829a34013d01a0b7c9405b929c2da63416c1a00b58cd04f00502d464c1693200ac98d05a06b02ce34c14619a0b301005952822c894016349a8b124d058525828a3341411950b024d457d2582bc64115d31a8ae188054069828032a15b00f0ad24d456525829434013f1950a78d3052468028832813e18e09c80d05612822ae93515649a0aaa4b0550c9a2a66351523148a8988054068029e32a1370200a7250453526a29893414b4960a50cd052465426c04014849a8a3a4d051925828662a1451a00a20ca84d406828695814231a0a08d0050066827e32813e18e09a00d04f526a27893413b49609d18804e465427031e13702609b01004d406826802a13392809925384c0c5026234e1261a609200704c0c5025832812f7a209719084b466825862912b3100950cd44a465225031f12618f0938c5048c03c24c94c1220080929938490650246028122008090c94048129c23662811919a08a8ca047de8a23cf4411d32108e0ca046cc5022634c11719a089007046868022832811931a88c18d045cc5222c62011100f08a98a4450c4022631e11000f089993043c02022431c11101a088007043c0202089410fd49a88724b03c46981d43340e4195068810042de98212c4c1064a6881a5043f126a21a92c10c31a8748cd038c6541b804c0d0020085bd304218981f693510a4960780d003a06681c432a1097a6084313040526a20e92c0fe3150778d0037c6541b604c0cf01a0833d303f92b02006340fa3140770d0039c6501bc31c0da02606700d04164a0208f4410362108125384052842006420f93140768cd03986501ba31c0ff02706c81083f9e9a1faf440fc62107da5083e8c841f26280e01a60760cd036008419a0280c400e07c49403dde9c1ecc4e0f54a707a0d003946501e604e0f201a078bd103c18841de9420ee32187698d43b0c521d66200d402106380d030c03c1d4f440e9621074250839cc861cc6290e53100700c7834c08418c0280c200f0723d1038d8841c49420e1327070193037cc841bc3420dd19406901083140501820100dc7a606da530368c9a1b26350d831486b988035866a1aa3140d402006980a034803c1a2f440d0621067a508338c8619a6290cc3100658d0c32863e1923150c818a06380d031805018a01e0c418e06180d03080381820100c07a205fb1082f8c841780280bd02605d80d02f40981789400bb02605d25902e52b017094c0b74a005b24d02d4cc81686580b332605919002c4c681603640af1ac0570d302b46801583340ab03205501602a40981500400a701a0531960294c801486340a31a60510d0028465114004c0a032004f8d3027868013a32809c02c04d81302680681326400981ac04b8d0025866812a0280944a6049a4d0248c9812264009031a0478d6023869811a34008c02c0458100228c5011234008819a0438d0021866810a04c08431a0418d3020866810294c08049a03f99301f8c800fa63482702603e0d001ec6680f432881f02041001001e4c680f095807732603b19001d4c680e83580731a60390cd01c40b30a805807001ac2900d01bc03a0dc011851004036b1341b18820d6c3806a49b03499301a0c6c0ce340066194032813419006e0c602906200e83080460c40100c034005f19402f01360fc0980ba02905c00e82d80460f40100b434c05902682c00a61140500ae01d056008c2200201552820a894005349a82924d01452580a064c04f32002718d0134c5409835804b1a60250cd012465409004004731a82318a4114c5008862004319a0210c7810403c08063503f31a01f18a40f4c4007834003b19401d0c780e403c0712500377a701b31380d529c06864f03331a81918a40c4c4006034002f1940170c780b409c05803402b00f01519000a46980503400274a60130d6009469804833402302601100d008409804064001f32000f0d3007468003832801b1a000d00a00643ff02c1fe0180fe80b87ec0583ee02a1ef8120f700a07b404c3d60241e70110efc0007780403ba01e1db00e0eb80686fe01437c0181bd00b0dd80506dc0242fe01017e0070be80305ec0142ee0080ff00307f00103f40041f60000f7 17 5 13 11 1 6
def s84Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 0x1a5ca49a5c349a5c131a58131454818e53918e51201a50e00e50901450401a4fe4a04f001a4e701a4e34a04e231a4d31a04cd01b4b76204b14a04af31a4ac3144ab1a04a80204a619a4a519b4a30154a361c4a231b4a201449f31a49b49a49a61c49931049901b49949a49832049831449749a49661c49531049519b49500f49562049449a49349a49231049249a49132049119a48c61c48a31b48a19448561c48249648232047f31047c32047b31447531a46f31a46d61c44218e43918ec3861c43661c43561c426194425194c2461c42261c42161c41d61c41b61c41a61c41661c41561c41061c3f218f3f219a3ee61c3ea4a03e849a3e84a03d64a03d561c3d4314bd43103d43143d349a3c731a3a83203a61943a60143a631a3a23203a131a3a01a039d61c39119b39131a38c61c38749ab8718a38701a38261c38031038018a38062037e31a37e32037d4a037c31a37c49a37b49a37a31a37a49a37861c37618a37649a37431a37449a37201a36001435d00835c02035949635061c34f00e33f00e33731a33331a33119a32861c32501431c01431761c316314b1631031601b31600f31649a31331a31231430901430949a30549a3043142fe31a2fd3142fd49a2fc3142f701a2f63142f561c2ef3102ef18f2ef18e2ee0142ed18e2ec01a2ec00e2ec49a2e23142e24962db49a2d931a2d96202d831a2d83142d84a02d76202d64a02d54962d449a2d231a2d26202d16202d06202cf31a2ce49a2cd3142cc19a2cb3142ca19a2ca1942ca6202c13142c049a2bd61c2bb18a2bb6202b44962b04962af49aaad4962ad3152ad61c2ac49b2ac18a2ac6202ab3142aa31a2a961c2a849b2a8314aa83102a8194aa84962a74962a649a2a561c2a449b2a43102a46202a361c2a049b2a03102a031a29e49629c31529c49a29b31429a19a29a19a2993202981a028e01a28d1a02890202841a028119428101a28001a27f1a027b02027519a27402027402027219a2711a026c02026c4a026b4a026a1a02681a02671a02664a626549a2654a62644a62631a025e49a25d49a25b4a62584a02584a025602625601a25602025501a2554a625201a24f4a024c02024b1a024a01a24a0202494a62484a02474a62460202460202451a02444a62424a624102023f7a223c4a123c4a02397a22384a12387a22376212377a22364a12363212367a22354a1235314a331a02311a0a2f194a2f18a22f194a2d18a22d4a022c31a22b01aa2a00422a19aa2918a2296202266202254a0225620a2149b22131a21e7a221b31b21a02121a7a22184a12181a121801a21832021631aa1331021362621132621131a2117a621031a2104a620f320a0e31aa0e314a0e31020e1a0a0e19aa0e18a20e00920e7a220d32120d01a20d49a20c621209314a0931020918f20902120962020849a20732620749a20631020649a20532020549a204320a0431020402020400f2047a22024a120202120219aa0018ea0018a20049a1ff1941fe1949fd1941fd7a21fc61c1fc61c9fb61c1fb31b1fb3101fa3201f91a61f91a09f81a01f819a9f718a9f718a1f74a11f54a11f449a1f431a1f07a21ef7a21ee49a9ee0151ee19a1ed1941ed7a21ec1a11ec7a21eb31a9eb3101eb1a11eb00f1eb6261ea6261e93201e94a61e84a61e77a21e61a11e63261e43209e131a9e13149e13101e11a09e119a9e118a1e10091e11a01db1a61da3201d96261d86261d71a01d64a61d319a1d13201cf31a1cf4a61ce4a61cd4a61cc7a21ca6211ca3149ca7a21c96211c901a9c96261c87a21c77a21c419a1c41941c31949c27a21c04a11c031b1c07a21bf7a21be3211be61c9bd61c1bd31b9bd3101bd18f1bd19a1bc4a01bb1a01bb7a21b86211b83151b87a21b76211b77a21b66211b649a1b53141b519a1b519a1b44a01b261c9b061c1b049b9b04961b03151b001b9b07a21af6211af3141af01a9af4a01ac4a01ab61c9aa61c1aa31b9aa3149aa3101aa01b9aa00f9aa7a21a96211a93141a901a9a96201a549a1a57a21a16211a14a11a131a9a13149a13101a16209a061c1a049b1a03149a03101a062619f62019e1a019e19a19d4a619c4a019c62019b4a619b49a19b6261996261987a219749a99749619731519719a19749a19619a1966201954a619549a19562099461c1944a019449b19419b19418c1917a61904a61904a01904a618f62618e62018e4a618e7a218d49a98d49618d31518d02118d49a18c31418c4a618b4a098a49a98a49618a32018a31518a31a98631018631018549a17e32017d32017a7a21796211793211797a217762117732117718e9770211777a217319417219a1717a216e7a216d62096d49b16d32116d7a216c19a1690261670201677a21654a11651a116549a1647a21634a11631a616032015e1a015a49a1587a21574a115731a95731015762015531a1553261544a615332015349a15249a95149615132095131a9513149513101511a095119a95118a15100915149a14e7a214d4a114d49a94b49614b7a21483211481a014749a94649a1464961463201431941434a614231a14231414000e13f7a213d31013d01a13d02613c02013c49a13b31a13b49a13949a93849a13849613832093831a93831493831013818a13801513800913849a93749a13749613718a13701513700913749613631013601513600f1364a613500e1353201327a21311a113149a92b19a12a4a61291941293149287a21251a112519b12502112532112401492400e9240089240041241a012301b12361c11e61c91d61c11d7a211c7a211a4a111a61c91961c11931b1193141187a211600e11318e11202011061c10c4a090c7a610b61c10a61c1097a61086261084a010462010249a10119410101a10149a0fe7a60fd4a00fd49a0fd6200fc49a0fb1940fb01a0fb7a20fa49a8fa4960fa3150fa0210fa0150fa6200f76200f64a00f67a20f54a10f53210f56200f43200f401a0f47a20f36210f301a0f34960f24960f16200f04960f07a20ee61c0ee4a10ee49b0ee31b0ee0210ee6208ed61c0ed49b0ed31b0ed3140ed7a20ec6210ec4a10ec0210ec4960eb4960ea6200e94960e96200e87a20e761c0e749b0e731b0e70210e77a20e66210e64a10e60210e631a0e53200e431a0e46200e31a40e361c0e149b0e131b0e16200e04a00e03140e049a0df1a00df01a0df00e0df7a20de4960de3150de1a10de19b0de19a0de1950de0210de0150de4960dd31a8dd4960dc6200da4a00da3200da7a60d96200d93200d93140d97a60d84a60d87a60d76260d77a60d64a60d64a00d53208d531a8d53148d53100d519a8d518a0d56200d43208d43148d43100d41948d418a0d46200d33260d33200d31a00d31940d34960d24960d131a8d16200d04960d06200cf6208ce61c0ce49b0ce31b0ce7a20cd6210cd4a10cd3100cd01a0cd7a60cc6260cc3140cb31a0ca7a20c96210c94a10c93148c93100c91948c961c0c849b0c831b8c83148c83100c801b8c800f8c80048c80040c861c0c749b0c731b8c73100c719b8c718f8c718a8c718a0c761c0c649b0c63210c63200c631b0c619b0c60088c60040c600e0c518e0c40210c20200c23210c04a10bf49a0bf3260bb31a0bb1a00bb01a0bb3260ba3200ba1a60ba1a00ba0200ba3260b91a60b90200b901a0b93260b831a0b81a00b80260b801a0b83260b731a0b71a60b719a0b74ac0b64a60b64a00b649a0b64ac0b54a60b44a00b449a0b44ac0b34ac0b24ac0b14a60b149a0b11a00b14a00b01ac0b01a60b019a0b04ac0af4a60af49a0af1ac0af1a60af19a0af1ac0ae1a60ae1a00ae19a0ae49a0ad1ac0ad1a60ad1a00ad4ac0ac4a00ac1a60ac19a0ac02c0ac0200ac4ac0ab4a60ab1a00ab0200ab4a60aa4a00aa1a60aa1a00aa0260aa0200aa4ac0a94a00a91a60a902c0a90200a901a0a94ac0a84a00a81a60a819a0a80260a801a0a89280a76270a71a00a79280a56270a53270a51940a53260a431a0a33260a201a0a10140a11a089d19489d18a09d02609d32009c31a09b1a089b18a09b01a09b01409b9280997a709962709932709919a09701409631a0951a009519a09501a0959280946270941a709419a0940200944a009249a09232089131a89131009100f0914a609032689032089031489031009019a09049a08f1a008f4a008e1a008e49a08d32088d31008d1a008d18f08d02608d4a008c49a08c1a008c19a08c02008c7a288b7a208b4a108b31408919a88618a88618a0860200867a20846210844a108431a0824a007f49a07f92807932007931a0791a70794a60784a607732087731a87731007700f0774a607632687531a8753148753100751a007519a0741a007332c0723260723200721ac0721a007262c0713260713200711ac0711a60714ac07031a0701ac0701a607019a0704ac06f32606f32006f31a06f7a606d4a606d4a006d31a86d4a606c62606b62006b4a606b7a286a7a206a4a186a49a86a49606a31506a19a06a02186a01586a9280697a706949a06931406919a06902086901486962086861c06849b06832006831b06800e8684a086749a8674960673200673150677a68667a20666210664a106631a8663148663100661a606619a0667a60654ac0654a00651a606519a06562686462086461c0644a606449b06431b0641a006419a06318e06362686262086261c06249b06232606231b06219486219406200e86131a85f31005f1a605f19a05f1a005e19a05d18e05d19405c7a205b62105b32105b02185b92805a4a705a1a705a1a60593148581a60581a60579280554a705531a0551a705549a0549280534a705331a0531a005319a0533260523200521ac0521a60520200524a08514a005149a85149a05149605149a85049605032085031a85031005000f05049a84f49604f4a084d49a84d49a04d49604d32684d31a84d31484d31004d1a004d19504d4a084c49a84c49a04c49604c19a04c19504c49a84b49a04b49604b1a004b19504b4ac04a31a04a1a004a19a04a19404a18e04a49a84949a04949604931004919504918f04902604902004901a0490150499280484a70481a70483140477a204632104619a04531484431004419a84419484418f84418a0444a60433270421940420140420080429280414a70417a28407a204032104019404031403f1a003e31a83d31a03d31483d31003d31483c31003c32603b18e03a01a03a00e03a00803a49603949603831a8387a60374960377a60366260364960367a60359280347a20346210344a70344a10343210340270347a68337a20336210334a10333210333140339280327a70326270324a70321a003202703201a0327a20316210314a103132183131a8313148313100317a20306210304a10303218303148303100307a202f62102f4a102f32702f32602f32102f1a102f19402f7a602e4a602e32682e31a82e31482e31002e19a82e18a02e02002e01402e00f02e7a202d62102d4a102d32182d31482d31002d1a182d18f82d18a82d18a02d01a02d01402d00f02d18e02c01a02c00e02c00802c7a202a62102a32102a0260244a00230260234b201a4ac01a4a601a4a001a49a01a33201a32c01a32601a32001a31a01a1b201a1ac01a1a601a1a001a19a01a03201a02c01a02601a02001a01a01a32c01932001931a0191a60191a00191940193200181a60181a001819401802c01802601801a0183200171ac0171a001719a0170140174a601649a01632601632001631a0161ac0161a60161a001602c0160200163140151a001519a0151a001419a01402601431a0131a601319a0134a601249a01232601232001231a0121a001119a01119401131a00f4ac00e32600e32000e31a00e1ac00e1a600e19a00e02c80e01a80e00e80e00880e62680d62080d61c00d49b00d32600d31b00d1a000d19400d02680d01b80d01480d00e80d00880d1a000c19400c02680c01480c00e80c00880c1a600b02680b01480b00e80b00880b4a080a4a000a49a80a49a00a49600a32600a32000a31a00a31500a1ac00a1a600a19a00a19500a02000a31a80931480931400931000919a00918f00900f00931a80831a0083148083100081a000819400818f00800f0089280077a70076270074a700732780731a8073148073100071a000719400718f00702700701a00700f0073200061a60061a00064a60051ac0051a600519a00502600501a0050260043200033200021a60021a00021940021a00010140010ff8000fe8000fd8000fb8000f78000f68000f58000f38000ef8000ee8000ed8000eb8000df8000de8000dd8000db8000bf8000bf0000be8000bd8000bb80007f80007f00007e80007d80007b800 i
def s84Tags := dagTraceTags s84Mask 40 (dagTagBases s84StockWords 0x14141414148080808080020202020248484848482121212121e0e0e0e0e0101010101008080808080707070707 0x8204081020214284091250a142840808102040810408112244c0800000003c78f0e0c003070f1e3c0000000103 40) 9 s84Data
def s84States := dagTrace s84Mask s84StockWords 9 s84Data
def s84Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x110c8031d092b9ac5aa1194df5b5f14 5 i.val)
def s84Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x110c8031d092b9ac5aa1194df5b5f14 5 i.val)
def s84MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x20, 10), (0x200, 7), (0x100, 9), (0x80, 11), (0x40, 13), (0x1, 20), (0x10, 17), (0x8, 19), (0x4, 21), (0x2, 23)], [(0x100000, 20), (0x1000000, 23), (0x800000, 21), (0x400000, 19), (0x200000, 17), (0x8000, 10), (0x80000, 13), (0x40000, 11), (0x20000, 9), (0x10000, 7)])], s84Move0Map, s84Move0Inverse)]
def s84Moves := dagMoves s84MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Autos : DagMovesOK s84Mask s84Goal 25 s84Moves := dagMovesOfCheck (by decide +kernel)
def s84Check := dagCheckNode s84Mask s84Goal s84Chart (dagKnownCloses s84Goal s84Cuts) 1521 s84States s84Moves s84Links s84Sample s84Tags
def s84RootAt (token : Nat) : Bool :=
  let s := rootState s84StockWords 9 token
  !dagAllowedRoot s84Witnesses s.2.1 || dagLocal s84Mask s84Goal s84Chart (dagKnownCloses s84Goal s84Cuts) s ||
  dagRef 1521 s84States s84Moves s84Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock0 : treeBlock 0 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock64 : treeBlock 64 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock128 : treeBlock 128 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock192 : treeBlock 192 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock256 : treeBlock 256 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock320 : treeBlock 320 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock384 : treeBlock 384 64 s84RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84RootBlock448 : treeBlock 448 64 s84RootAt = true := by decide +kernel
theorem s84Roots : dagCheckRoots s84Mask s84Goal s84Chart (dagKnownCloses s84Goal s84Cuts) s84Witnesses (dagRef 1521 s84States s84Moves s84Links 0) s84StockWords 9 = true := (@treeBlock_merge 0 256 256 s84RootAt (@treeBlock_merge 0 128 128 s84RootAt (@treeBlock_merge 0 64 64 s84RootAt s84RootBlock0 s84RootBlock64) (@treeBlock_merge 128 64 64 s84RootAt s84RootBlock128 s84RootBlock192)) (@treeBlock_merge 256 128 128 s84RootAt (@treeBlock_merge 256 64 64 s84RootAt s84RootBlock256 s84RootBlock320) (@treeBlock_merge 384 64 64 s84RootAt s84RootBlock384 s84RootBlock448)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block0 : treeBlock 0 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block16 : treeBlock 16 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block32 : treeBlock 32 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block48 : treeBlock 48 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block64 : treeBlock 64 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block80 : treeBlock 80 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block96 : treeBlock 96 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block112 : treeBlock 112 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block128 : treeBlock 128 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block144 : treeBlock 144 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block160 : treeBlock 160 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block176 : treeBlock 176 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block192 : treeBlock 192 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block208 : treeBlock 208 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block224 : treeBlock 224 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block240 : treeBlock 240 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block256 : treeBlock 256 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block272 : treeBlock 272 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block288 : treeBlock 288 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block304 : treeBlock 304 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block320 : treeBlock 320 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block336 : treeBlock 336 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block352 : treeBlock 352 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block368 : treeBlock 368 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block384 : treeBlock 384 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block400 : treeBlock 400 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block416 : treeBlock 416 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block432 : treeBlock 432 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block448 : treeBlock 448 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block464 : treeBlock 464 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block480 : treeBlock 480 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block496 : treeBlock 496 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block512 : treeBlock 512 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block528 : treeBlock 528 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block544 : treeBlock 544 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block560 : treeBlock 560 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block576 : treeBlock 576 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block592 : treeBlock 592 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block608 : treeBlock 608 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block624 : treeBlock 624 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block640 : treeBlock 640 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block656 : treeBlock 656 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block672 : treeBlock 672 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block688 : treeBlock 688 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block704 : treeBlock 704 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block720 : treeBlock 720 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block736 : treeBlock 736 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block752 : treeBlock 752 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block768 : treeBlock 768 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block784 : treeBlock 784 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block800 : treeBlock 800 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block816 : treeBlock 816 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block832 : treeBlock 832 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block848 : treeBlock 848 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block864 : treeBlock 864 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block880 : treeBlock 880 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block896 : treeBlock 896 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block912 : treeBlock 912 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block928 : treeBlock 928 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block944 : treeBlock 944 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block960 : treeBlock 960 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block976 : treeBlock 976 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block992 : treeBlock 992 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1008 : treeBlock 1008 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1024 : treeBlock 1024 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1040 : treeBlock 1040 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1056 : treeBlock 1056 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1072 : treeBlock 1072 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1088 : treeBlock 1088 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1104 : treeBlock 1104 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1120 : treeBlock 1120 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1136 : treeBlock 1136 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1152 : treeBlock 1152 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1168 : treeBlock 1168 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1184 : treeBlock 1184 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1200 : treeBlock 1200 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1216 : treeBlock 1216 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1232 : treeBlock 1232 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1248 : treeBlock 1248 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1264 : treeBlock 1264 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1280 : treeBlock 1280 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1296 : treeBlock 1296 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1312 : treeBlock 1312 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1328 : treeBlock 1328 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1344 : treeBlock 1344 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1360 : treeBlock 1360 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1376 : treeBlock 1376 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1392 : treeBlock 1392 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1408 : treeBlock 1408 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1424 : treeBlock 1424 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1440 : treeBlock 1440 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1456 : treeBlock 1456 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1472 : treeBlock 1472 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1488 : treeBlock 1488 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1504 : treeBlock 1504 16 s84Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Block1520 : treeBlock 1520 1 s84Check = true := by decide +kernel
theorem s84Blocks : treeBlock 0 1521 s84Check = true := (@treeBlock_merge 0 768 753 s84Check (@treeBlock_merge 0 384 384 s84Check (@treeBlock_merge 0 192 192 s84Check (@treeBlock_merge 0 96 96 s84Check (@treeBlock_merge 0 48 48 s84Check (@treeBlock_merge 0 16 32 s84Check s84Block0 (@treeBlock_merge 16 16 16 s84Check s84Block16 s84Block32)) (@treeBlock_merge 48 16 32 s84Check s84Block48 (@treeBlock_merge 64 16 16 s84Check s84Block64 s84Block80))) (@treeBlock_merge 96 48 48 s84Check (@treeBlock_merge 96 16 32 s84Check s84Block96 (@treeBlock_merge 112 16 16 s84Check s84Block112 s84Block128)) (@treeBlock_merge 144 16 32 s84Check s84Block144 (@treeBlock_merge 160 16 16 s84Check s84Block160 s84Block176)))) (@treeBlock_merge 192 96 96 s84Check (@treeBlock_merge 192 48 48 s84Check (@treeBlock_merge 192 16 32 s84Check s84Block192 (@treeBlock_merge 208 16 16 s84Check s84Block208 s84Block224)) (@treeBlock_merge 240 16 32 s84Check s84Block240 (@treeBlock_merge 256 16 16 s84Check s84Block256 s84Block272))) (@treeBlock_merge 288 48 48 s84Check (@treeBlock_merge 288 16 32 s84Check s84Block288 (@treeBlock_merge 304 16 16 s84Check s84Block304 s84Block320)) (@treeBlock_merge 336 16 32 s84Check s84Block336 (@treeBlock_merge 352 16 16 s84Check s84Block352 s84Block368))))) (@treeBlock_merge 384 192 192 s84Check (@treeBlock_merge 384 96 96 s84Check (@treeBlock_merge 384 48 48 s84Check (@treeBlock_merge 384 16 32 s84Check s84Block384 (@treeBlock_merge 400 16 16 s84Check s84Block400 s84Block416)) (@treeBlock_merge 432 16 32 s84Check s84Block432 (@treeBlock_merge 448 16 16 s84Check s84Block448 s84Block464))) (@treeBlock_merge 480 48 48 s84Check (@treeBlock_merge 480 16 32 s84Check s84Block480 (@treeBlock_merge 496 16 16 s84Check s84Block496 s84Block512)) (@treeBlock_merge 528 16 32 s84Check s84Block528 (@treeBlock_merge 544 16 16 s84Check s84Block544 s84Block560)))) (@treeBlock_merge 576 96 96 s84Check (@treeBlock_merge 576 48 48 s84Check (@treeBlock_merge 576 16 32 s84Check s84Block576 (@treeBlock_merge 592 16 16 s84Check s84Block592 s84Block608)) (@treeBlock_merge 624 16 32 s84Check s84Block624 (@treeBlock_merge 640 16 16 s84Check s84Block640 s84Block656))) (@treeBlock_merge 672 48 48 s84Check (@treeBlock_merge 672 16 32 s84Check s84Block672 (@treeBlock_merge 688 16 16 s84Check s84Block688 s84Block704)) (@treeBlock_merge 720 16 32 s84Check s84Block720 (@treeBlock_merge 736 16 16 s84Check s84Block736 s84Block752)))))) (@treeBlock_merge 768 384 369 s84Check (@treeBlock_merge 768 192 192 s84Check (@treeBlock_merge 768 96 96 s84Check (@treeBlock_merge 768 48 48 s84Check (@treeBlock_merge 768 16 32 s84Check s84Block768 (@treeBlock_merge 784 16 16 s84Check s84Block784 s84Block800)) (@treeBlock_merge 816 16 32 s84Check s84Block816 (@treeBlock_merge 832 16 16 s84Check s84Block832 s84Block848))) (@treeBlock_merge 864 48 48 s84Check (@treeBlock_merge 864 16 32 s84Check s84Block864 (@treeBlock_merge 880 16 16 s84Check s84Block880 s84Block896)) (@treeBlock_merge 912 16 32 s84Check s84Block912 (@treeBlock_merge 928 16 16 s84Check s84Block928 s84Block944)))) (@treeBlock_merge 960 96 96 s84Check (@treeBlock_merge 960 48 48 s84Check (@treeBlock_merge 960 16 32 s84Check s84Block960 (@treeBlock_merge 976 16 16 s84Check s84Block976 s84Block992)) (@treeBlock_merge 1008 16 32 s84Check s84Block1008 (@treeBlock_merge 1024 16 16 s84Check s84Block1024 s84Block1040))) (@treeBlock_merge 1056 48 48 s84Check (@treeBlock_merge 1056 16 32 s84Check s84Block1056 (@treeBlock_merge 1072 16 16 s84Check s84Block1072 s84Block1088)) (@treeBlock_merge 1104 16 32 s84Check s84Block1104 (@treeBlock_merge 1120 16 16 s84Check s84Block1120 s84Block1136))))) (@treeBlock_merge 1152 192 177 s84Check (@treeBlock_merge 1152 96 96 s84Check (@treeBlock_merge 1152 48 48 s84Check (@treeBlock_merge 1152 16 32 s84Check s84Block1152 (@treeBlock_merge 1168 16 16 s84Check s84Block1168 s84Block1184)) (@treeBlock_merge 1200 16 32 s84Check s84Block1200 (@treeBlock_merge 1216 16 16 s84Check s84Block1216 s84Block1232))) (@treeBlock_merge 1248 48 48 s84Check (@treeBlock_merge 1248 16 32 s84Check s84Block1248 (@treeBlock_merge 1264 16 16 s84Check s84Block1264 s84Block1280)) (@treeBlock_merge 1296 16 32 s84Check s84Block1296 (@treeBlock_merge 1312 16 16 s84Check s84Block1312 s84Block1328)))) (@treeBlock_merge 1344 96 81 s84Check (@treeBlock_merge 1344 48 48 s84Check (@treeBlock_merge 1344 16 32 s84Check s84Block1344 (@treeBlock_merge 1360 16 16 s84Check s84Block1360 s84Block1376)) (@treeBlock_merge 1392 16 32 s84Check s84Block1392 (@treeBlock_merge 1408 16 16 s84Check s84Block1408 s84Block1424))) (@treeBlock_merge 1440 48 33 s84Check (@treeBlock_merge 1440 16 32 s84Check s84Block1440 (@treeBlock_merge 1456 16 16 s84Check s84Block1456 s84Block1472)) (@treeBlock_merge 1488 16 17 s84Check s84Block1488 (@treeBlock_merge 1504 16 1 s84Check s84Block1504 s84Block1520)))))))
theorem s84Known : Known s84Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s28Stock) s24Stock) s22Stock) s56Stock) s54Stock) s53Stock) s52Stock) s51Stock) s50Stock) s36Stock) s33Stock) s32Stock) s78Stock) s76Stock) s77Stock) s75Stock) s69Stock) s68Stock) s67Stock) s61Stock) s60Stock) s59Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84StockWords s84Goal 10 := by
  apply lowerDag _ _ _ _ s84Autos _ _ _ s84Known _ s84Roots s84Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s84StockWords; decide +kernel
  · decide +kernel
  · simp only [s84Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s85Mask : Nat := 0x1ffffff
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85StockWords : List Nat := projectDAGStock s85Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85StockWords, 11, s85Goal)
def s85Cuts : List (Nat × List Nat × Nat × Nat) := [s83Fact, s84Fact]
def s85Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 6, 10, 12, 19, 20, 21, 23, 0, 0, 1, 3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17], rfl⟩
def s85Sample : (Nat × Nat) := (0x905c2215080501e13070301a0a058181204040080e000885c2015078501c1306830160a048181004038080a000805c1e15070501a1305830120a040180e040280806000785c1c1506850161304830100a038180a04018080200, 40)
def s85Witnesses := unpackWitnesses s85StockWords []
def s85Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s85Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s85Tags := dagTraceTags s85Mask 40 (dagTagBases s85StockWords 0x11044110448020080200088220882242108421082449124491e0380e038010040100400c0300c030020080200801c0701c07 0x9048241208482412492406020100822110880411008140a040000000000f0380c02000e070381c001c0f0783c0000000403 40) 10 s85Data
def s85States := dagTrace s85Mask s85StockWords 10 s85Data
def s85MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s85Moves := dagMoves s85MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Autos : DagMovesOK s85Mask s85Goal 25 s85Moves := dagMovesOfCheck (by decide +kernel)
def s85Check := dagCheckNode s85Mask s85Goal s85Chart (dagKnownCloses s85Goal s85Cuts) 0 s85States s85Moves s85Links s85Sample s85Tags
def s85RootAt (token : Nat) : Bool :=
  let s := rootState s85StockWords 10 token
  !dagAllowedRoot s85Witnesses s.2.1 || dagLocal s85Mask s85Goal s85Chart (dagKnownCloses s85Goal s85Cuts) s ||
  dagRef 0 s85States s85Moves s85Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock0 : treeBlock 0 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock64 : treeBlock 64 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock128 : treeBlock 128 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock192 : treeBlock 192 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock256 : treeBlock 256 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock320 : treeBlock 320 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock384 : treeBlock 384 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock448 : treeBlock 448 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock512 : treeBlock 512 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock576 : treeBlock 576 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock640 : treeBlock 640 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock704 : treeBlock 704 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock768 : treeBlock 768 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock832 : treeBlock 832 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock896 : treeBlock 896 64 s85RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85RootBlock960 : treeBlock 960 64 s85RootAt = true := by decide +kernel
theorem s85Roots : dagCheckRoots s85Mask s85Goal s85Chart (dagKnownCloses s85Goal s85Cuts) s85Witnesses (dagRef 0 s85States s85Moves s85Links 0) s85StockWords 10 = true := (@treeBlock_merge 0 512 512 s85RootAt (@treeBlock_merge 0 256 256 s85RootAt (@treeBlock_merge 0 128 128 s85RootAt (@treeBlock_merge 0 64 64 s85RootAt s85RootBlock0 s85RootBlock64) (@treeBlock_merge 128 64 64 s85RootAt s85RootBlock128 s85RootBlock192)) (@treeBlock_merge 256 128 128 s85RootAt (@treeBlock_merge 256 64 64 s85RootAt s85RootBlock256 s85RootBlock320) (@treeBlock_merge 384 64 64 s85RootAt s85RootBlock384 s85RootBlock448))) (@treeBlock_merge 512 256 256 s85RootAt (@treeBlock_merge 512 128 128 s85RootAt (@treeBlock_merge 512 64 64 s85RootAt s85RootBlock512 s85RootBlock576) (@treeBlock_merge 640 64 64 s85RootAt s85RootBlock640 s85RootBlock704)) (@treeBlock_merge 768 128 128 s85RootAt (@treeBlock_merge 768 64 64 s85RootAt s85RootBlock768 s85RootBlock832) (@treeBlock_merge 896 64 64 s85RootAt s85RootBlock896 s85RootBlock960))))
theorem s85Blocks : treeBlock 0 0 s85Check = true := rfl
theorem s85Known : Known s85Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s84Stock) s83Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85StockWords s85Goal 11 := by
  apply lowerDag _ _ _ _ s85Autos _ _ _ s85Known _ s85Roots s85Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s85StockWords; decide +kernel
  · decide +kernel
  · simp only [s85Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_115879

open PEqualNP.Outside.L_meta_115879 in
theorem PEqualNP.Outside.L_meta_115879 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (12063829 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0xb81455
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s85Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
