import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28851

def N0 : List (List ℕ) := [[1, 6], [2, 8], [3, 9], [4, 10], [5, 7], [7, 11], [1, 2], [0, 1], [2, 3], [3, 4], [4, 5], [0, 7]]
def nV : ℕ := 12

def memL (xs : List ℕ) (y : ℕ) : Bool := xs.any (fun z => z == y)

def hasArc (added : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  memL (N0.getD a []) b || added.any (fun e => e.1 == a && e.2 == b)

def knownNbrs (added : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  N0.getD x [] ++ (added.filter (fun e => e.1 == x)).map Prod.snd

def walk (stem cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < stem.length then stem.getD i 0
  else cyc.getD ((i - stem.length) % cyc.length) 0

def chkLasso (added : List (ℕ × ℕ)) (sp cp sq cq : List ℕ) : Bool :=
  (0 < cp.length) && (0 < cq.length) &&
  (walk sp cp 0 == 2) && (walk sq cq 0 == 7) &&
  (List.range (sp.length + cp.length)).all (fun i =>
    hasArc added (walk sp cp i) (walk sp cp (i + 1))) &&
  (List.range (sq.length + cq.length)).all (fun i =>
    hasArc added (walk sq cq i) (walk sq cq (i + 1))) &&
  (List.range (sp.length + cp.length)).all (fun i =>
    (List.range (sq.length + cq.length)).all (fun j =>
      walk sp cp i != walk sq cq j))

inductive DTree where
  | lasso (sp cp sq cq : List ℕ) : DTree
  | branch (x : ℕ) (kids : List (ℕ × DTree)) : DTree

mutual
def chkTree : DTree → List (ℕ × ℕ) → Bool
  | .lasso sp cp sq cq, added => chkLasso added sp cp sq cq
  | .branch x kids, added =>
      let kn := knownNbrs added x
      (x < nV) && (kn.length < 3) &&
      (List.range nV).all (fun w => (w == x) || memL kn w || kids.any (fun kw => kw.1 == w)) &&
      chkKids x added kids

def chkKids (x : ℕ) (added : List (ℕ × ℕ)) : List (ℕ × DTree) → Bool
  | [] => true
  | (w, sub) :: rest => chkTree sub ((x, w) :: added) && chkKids x added rest
end

def refTree : DTree := (.branch 2 [(0,(.lasso [] [2,0,6] [] [7,1,8,3,4,5])),(1,(.branch 6 [(0,(.lasso [] [2,1] [7] [0,6])),(3,(.lasso [] [2,1] [] [7,0,6,3,4,5])),(4,(.lasso [] [2,1] [] [7,0,6,4,5])),(5,(.lasso [] [2,1] [] [7,0,6,5])),(7,(.lasso [] [2,1] [] [7,0,6])),(8,(.lasso [] [2,1] [] [7,0,6,8,3,4,5])),(9,(.lasso [] [2,1] [] [7,0,6,9,3,4,5])),(10,(.lasso [] [2,1] [] [7,0,6,10,4,5])),(11,(.lasso [] [2,1] [7] [0,6,11]))])),(4,(.branch 10 [(0,(.branch 8 [(0,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.branch 6 [(0,(.lasso [] [2,3,4,1] [7] [0,6])),(3,(.lasso [] [2,9,4,1] [] [7,0,6,3,10,5])),(4,(.branch 11 [(1,(.lasso [] [2,3,10,5,11,1] [] [7,0,6,4])),(2,(.lasso [] [2,3,4,5,11] [7] [0,1,8])),(3,(.lasso [2] [3,4,5,11] [7] [0,1,8])),(4,(.lasso [2,3] [4,5,11] [7] [0,1,8])),(5,(.lasso [2,3,4] [5,11] [7] [0,1,8])),(6,(.lasso [] [2,4,5,11,6] [7] [0,1,8,3,10])),(8,(.lasso [] [2,3,10,5,11,8] [] [7,0,6,4])),(9,(.lasso [2] [9,4,5,11] [7] [0,1,8,3,10])),(10,(.lasso [2,3] [10,5,11] [7] [0,1,8]))])),(5,(.lasso [] [2,3,4,1] [] [7,0,6,5])),(7,(.lasso [] [2,3,4,1] [] [7,0,6])),(8,(.lasso [] [2,3,4,1] [7] [0,6,8])),(9,(.lasso [] [2,4,1] [] [7,0,6,9,3,10,5])),(10,(.lasso [] [2,3,4,1] [] [7,0,6,10,5])),(11,(.lasso [] [2,3,4,1] [7] [0,6,11]))])),(2,(.lasso [] [2,3,4] [7] [0,1,8])),(3,(.lasso [2] [3,4] [7] [0,1,8])),(6,(.lasso [] [2,3,4,6] [7] [0,1,8])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,0,6] [] [7,1,4,5])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,0,6] [] [7,1,9,4,5])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7] [0,1,8])),(10,(.lasso [2,3] [4,10] [7] [0,1,8])),(11,(.lasso [] [2,4,11,0,6] [] [7,1,8,3,10,5]))])),(1,(.lasso [] [2,3,10,0,6] [7] [1,8])),(4,(.lasso [] [2,3,10,0,6] [] [7,1,8,4,5])),(5,(.lasso [] [2,3,10,0,6] [] [7,1,8,5])),(6,(.branch 0 [(2,(.lasso [] [2,3,10,0] [7] [1,8,6])),(3,(.lasso [2] [3,10,0] [7] [1,8,6])),(4,(.lasso [2] [4,5,11,0] [7] [1,8,6])),(5,(.lasso [2,4] [5,11,0] [7] [1,8,6])),(7,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.lasso [] [2,3,4,1] [] [7,0])),(2,(.lasso [] [2,3,4] [7,0] [1,8,6])),(3,(.lasso [2] [3,4] [7,0] [1,8,6])),(6,(.lasso [] [2,3,4,6,1] [] [7,0])),(8,(.lasso [] [2,3,4,8] [] [7,0])),(9,(.lasso [2] [3,4,9] [7,0] [1,8,6])),(10,(.lasso [2,3] [4,10] [7,0] [1,8,6])),(11,(.lasso [] [2,4,11,0,6] [] [7,1,8,3,10,5]))])),(8,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.lasso [] [2,9,4,1] [] [7,0,8,3,10,5])),(2,(.lasso [] [2,3,4] [7,0] [1,8,6])),(3,(.lasso [2] [3,4] [7,0] [1,8,6])),(6,(.lasso [] [2,9,4,6,1] [] [7,0,8,3,10,5])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,0,6] [] [7,1,4,5])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,0,6] [] [7,1,9,4,5])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7,0] [1,8,6])),(10,(.lasso [2,3] [4,10] [7,0] [1,8,6])),(11,(.lasso [] [2,4,11,0,6] [] [7,1,8,3,10,5]))])),(9,(.lasso [2] [3,10,0,9] [7] [1,8,6])),(10,(.lasso [2,3] [10,0] [7] [1,8,6])),(11,(.lasso [2,3,10] [0,11] [7] [1,8,6]))])),(7,(.lasso [] [2,3,10,0,6] [] [7,1,8])),(9,(.lasso [] [2,3,10,0,6] [] [7,1,8,9,4,5])),(10,(.branch 3 [(0,(.lasso [] [2,3,0,6] [] [7,1,8,10,4,5])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3])),(2,(.lasso [] [2,3] [] [7,0,1,8,10,4,5])),(5,(.lasso [] [2,3,5,11,0,6] [] [7,1,8,10,4])),(6,(.lasso [] [2,3,6] [] [7,0,1,8,10,4,5])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3])),(9,(.lasso [2] [3,9] [] [7,0,1,8,10,4,5])),(11,(.lasso [] [2,3,11,0,6] [] [7,1,8,10,4,5]))])),(11,(.lasso [] [2,3,10,0,6] [] [7,1,8,11]))])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3,10])),(2,(.branch 8 [(0,(.lasso [] [2,3,10] [7] [0,1,8])),(1,(.lasso [] [2,3,10] [7,0] [1,8])),(4,(.lasso [] [2,3,10] [] [7,0,1,8,4,5])),(5,(.lasso [] [2,3,10] [] [7,0,1,8,5])),(6,(.lasso [] [2,3,10] [7,0] [1,8,6])),(7,(.lasso [] [2,3,10] [] [7,0,1,8])),(9,(.lasso [] [2,3,10] [] [7,0,1,8,9,4,5])),(10,(.branch 3 [(0,(.lasso [] [2,3,0,6] [] [7,1,8,10,4,5])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3])),(2,(.lasso [] [2,3] [] [7,0,1,8,10,4,5])),(5,(.lasso [] [2,3,5,11,0,6] [] [7,1,8,10,4])),(6,(.lasso [] [2,3,6] [] [7,0,1,8,10,4,5])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3])),(9,(.lasso [2] [3,9] [] [7,0,1,8,10,4,5])),(11,(.lasso [] [2,3,11,0,6] [] [7,1,8,10,4,5]))])),(11,(.lasso [] [2,3,10] [7] [0,1,8,11]))])),(3,(.lasso [] [2,9,4,5,11,0,6] [7,1,8] [3,10])),(6,(.branch 8 [(0,(.lasso [] [2,3,10,6] [7] [0,1,8])),(1,(.lasso [] [2,3,10,6] [7,0] [1,8])),(4,(.lasso [] [2,3,10,6] [] [7,0,1,8,4,5])),(5,(.lasso [] [2,3,10,6] [] [7,0,1,8,5])),(6,(.branch 0 [(2,(.lasso [] [2,4,5,11,0] [7] [1,8,3,10,6])),(3,(.lasso [2] [3,4,5,11,0] [7] [1,8,6])),(4,(.lasso [] [2,3,10,6,1] [] [7,0,4,5])),(5,(.lasso [] [2,3,10,6,1] [] [7,0,5])),(7,(.lasso [] [2,3,10,6,1] [] [7,0])),(8,(.branch 1 [(0,(.lasso [] [2,3,10,6] [7] [0,1])),(3,(.lasso [] [2,9,4,5,11,0,8] [7] [1,3,10,6])),(4,(.lasso [] [2,3,10,6] [] [7,0,1,4,5])),(5,(.lasso [] [2,3,10,6] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,5,11,0,8] [7] [1,6])),(7,(.lasso [] [2,3,10,6] [] [7,0,1])),(9,(.lasso [] [2,3,10,6] [] [7,0,1,9,4,5])),(10,(.lasso [] [2,3,4,5,11,0,8] [7] [1,10,6])),(11,(.lasso [] [2,3,10,6] [7] [0,1,11]))])),(9,(.lasso [] [2,3,10,6,1] [] [7,0,9,4,5])),(10,(.lasso [2,3] [4,5,11,0,10] [7] [1,8,6])),(11,(.lasso [] [2,3,10,6,1] [7] [0,11]))])),(7,(.lasso [] [2,3,10,6] [] [7,0,1,8])),(9,(.lasso [] [2,3,10,6] [] [7,0,1,8,9,4,5])),(10,(.branch 3 [(0,(.lasso [] [2,3,0,6] [] [7,1,8,10,4,5])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3])),(2,(.lasso [] [2,3] [] [7,0,1,8,10,4,5])),(5,(.lasso [] [2,3,5,11,0,6] [] [7,1,8,10,4])),(6,(.lasso [] [2,3,6] [] [7,0,1,8,10,4,5])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3])),(9,(.lasso [2] [3,9] [] [7,0,1,8,10,4,5])),(11,(.lasso [] [2,3,11,0,6] [] [7,1,8,10,4,5]))])),(11,(.lasso [] [2,3,10,6] [7] [0,1,8,11]))])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3,10])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3,10])),(9,(.lasso [] [2,4,5,11,0,6] [7,1,8] [3,10,9])),(11,(.branch 9 [(0,(.lasso [] [2,9,0,6] [] [7,1,8,3,4,5])),(1,(.branch 6 [(0,(.lasso [] [2,9,1] [7] [0,6])),(3,(.lasso [] [2,9,1] [] [7,0,6,3,4,5])),(4,(.lasso [] [2,9,1] [] [7,0,6,4,5])),(5,(.lasso [] [2,9,1] [] [7,0,6,5])),(7,(.lasso [] [2,9,1] [] [7,0,6])),(8,(.lasso [] [2,9,1] [] [7,0,6,8,3,4,5])),(9,(.branch 5 [(0,(.lasso [] [2,4,5,0,6] [] [7,1,8,3,10,11])),(1,(.lasso [] [2,3,10,5,1] [] [7,0,6,9,4])),(2,(.lasso [] [2,3,10,5] [] [7,0,6,9,4])),(3,(.lasso [2] [3,10,5] [] [7,0,6,9,4])),(4,(.lasso [2,9] [4,5] [7] [0,1,8,3,10,11])),(6,(.lasso [] [2,9,4,5,6] [7] [0,1,8,3,10,11])),(8,(.lasso [] [2,3,10,5,8] [] [7,0,6,9,4])),(9,(.lasso [2] [9,4,5] [7] [0,1,8,3,10,11])),(10,(.lasso [2,3] [10,5] [] [7,0,6,9,4]))])),(10,(.lasso [] [2,9,1] [] [7,0,6,10,4,5])),(11,(.lasso [] [2,9,1] [7] [0,6,11]))])),(2,(.lasso [] [2,9] [] [7,0,1,8,3,4,5])),(5,(.lasso [] [2,9,5,11,0,6] [] [7,1,8,3,4])),(6,(.lasso [] [2,9,6] [] [7,0,1,8,3,4,5])),(7,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.branch 6 [(0,(.lasso [] [2,3,4,1] [7] [0,6])),(3,(.lasso [] [2,9,4,1] [] [7,0,6,3,10,5])),(4,(.branch 5 [(0,(.lasso [] [2,4,5,0,6] [] [7,1,8,3,10,11])),(1,(.lasso [] [2,3,10,5,1] [] [7,0,6,4])),(2,(.lasso [] [2,3,10,5] [] [7,0,6,4])),(3,(.lasso [2] [3,10,5] [] [7,0,6,4])),(4,(.lasso [2,9] [4,5] [7] [0,1,8,3,10,11])),(6,(.lasso [] [2,9,4,5,6] [7] [0,1,8,3,10,11])),(8,(.lasso [] [2,3,10,5,8] [] [7,0,6,4])),(9,(.lasso [2] [3,10,5,9] [] [7,0,6,4])),(10,(.lasso [2,3] [10,5] [] [7,0,6,4]))])),(5,(.lasso [] [2,3,4,1] [] [7,0,6,5])),(7,(.lasso [] [2,3,4,1] [] [7,0,6])),(8,(.lasso [] [2,9,4,1] [] [7,0,6,8,3,10,5])),(9,(.lasso [] [2,3,4,1] [] [7,0,6,9])),(10,(.lasso [] [2,3,4,1] [] [7,0,6,10,5])),(11,(.lasso [] [2,3,4,1] [7] [0,6,11]))])),(2,(.lasso [] [2,9,4] [] [7,0,1,8,3,10,5])),(3,(.branch 8 [(0,(.lasso [2] [3,4] [7] [0,1,8])),(1,(.lasso [2] [3,4] [7,0] [1,8])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,8,4])),(5,(.lasso [2] [3,4] [] [7,0,1,8,5])),(6,(.lasso [2] [3,4] [7,0] [1,8,6])),(7,(.lasso [2] [3,4] [] [7,0,1,8])),(9,(.lasso [2] [3,4] [] [7,0,1,8,9])),(10,(.lasso [2] [3,4] [] [7,0,1,8,10,5])),(11,(.lasso [2] [3,4] [7] [0,1,8,11]))])),(6,(.lasso [] [2,9,4,6] [] [7,0,1,8,3,10,5])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,4])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,4,8] [] [7,0,1,9])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [9,4] [] [7,0,1,8,3,10,5])),(10,(.branch 3 [(0,(.lasso [2,9] [4,10] [7] [0,1,8,3])),(1,(.lasso [2,9] [4,10] [7,0] [1,8,3])),(2,(.branch 8 [(0,(.lasso [2,3] [4,10] [7] [0,1,8])),(1,(.lasso [2,3] [4,10] [7,0] [1,8])),(4,(.lasso [] [2,3] [] [7,0,1,8,4,5])),(5,(.lasso [2,3] [4,10] [] [7,0,1,8,5])),(6,(.lasso [2,3] [4,10] [7,0] [1,8,6])),(7,(.lasso [2,3] [4,10] [] [7,0,1,8])),(9,(.lasso [2,3] [4,10] [] [7,0,1,8,9])),(10,(.lasso [] [2,3] [] [7,0,1,8,10,4,5])),(11,(.lasso [2,3] [4,10] [7] [0,1,8,11]))])),(5,(.lasso [2,9] [4,10] [] [7,0,1,8,3,5])),(6,(.lasso [2,9] [4,10] [7,0] [1,8,3,6])),(7,(.lasso [2,9] [4,10] [] [7,0,1,8,3])),(8,(.lasso [2,9] [4,10] [7,0,1] [8,3])),(9,(.lasso [2] [4,10] [7,0,1,8] [3,9])),(11,(.lasso [2,9] [4,10] [7] [0,1,8,3,11]))])),(11,(.lasso [] [2,4,11,0,6] [] [7,1,8,3,10,5]))])),(8,(.branch 1 [(0,(.lasso [] [2,9,8] [7] [0,1])),(3,(.lasso [] [2,9,8] [] [7,0,1,3,4,5])),(4,(.lasso [] [2,9,8] [] [7,0,1,4,5])),(5,(.lasso [] [2,9,8] [] [7,0,1,5])),(6,(.lasso [] [2,9,8] [7,0] [1,6])),(7,(.lasso [] [2,9,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,9,4])),(10,(.lasso [] [2,9,8] [] [7,0,1,10,4,5])),(11,(.lasso [] [2,9,8] [7] [0,1,11]))])),(10,(.lasso [] [2,9,10,5,11,0,6] [] [7,1,8,3,4])),(11,(.lasso [] [2,9,11,0,6] [] [7,1,8,3,4,5]))]))])),(5,(.lasso [] [2,5,11,0,6] [] [7,1,8,3,4])),(6,(.lasso [] [2,6] [] [7,0,1,8,3,4,5])),(7,(.branch 8 [(0,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.branch 6 [(0,(.lasso [] [2,3,4,1] [7] [0,6])),(3,(.lasso [] [2,9,4,1] [] [7,0,6,3,10,5])),(4,(.branch 11 [(1,(.lasso [] [2,3,10,5,11,1] [] [7,0,6,4])),(2,(.lasso [] [2,3,4,5,11] [7] [0,1,8])),(3,(.lasso [2] [3,4,5,11] [7] [0,1,8])),(4,(.lasso [2,3] [4,5,11] [7] [0,1,8])),(5,(.lasso [2,3,4] [5,11] [7] [0,1,8])),(6,(.lasso [] [2,3,4,5,11,6] [7] [0,1,8])),(8,(.lasso [] [2,3,10,5,11,8] [] [7,0,6,4])),(9,(.lasso [2] [9,4,5,11] [7] [0,1,8])),(10,(.lasso [2,3] [10,5,11] [7] [0,1,8]))])),(5,(.lasso [] [2,3,4,1] [] [7,0,6,5])),(7,(.lasso [] [2,3,4,1] [] [7,0,6])),(8,(.lasso [] [2,3,4,1] [7] [0,6,8])),(9,(.branch 11 [(1,(.lasso [] [2,3,10,5,11,1] [] [7,0,6,9,4])),(2,(.lasso [] [2,3,4,5,11] [7] [0,1,8])),(3,(.lasso [2] [3,4,5,11] [7] [0,1,8])),(4,(.lasso [2,3] [4,5,11] [7] [0,1,8])),(5,(.lasso [2,3,4] [5,11] [7] [0,1,8])),(6,(.lasso [] [2,3,4,5,11,6] [7] [0,1,8])),(8,(.lasso [] [2,3,10,5,11,8] [] [7,0,6,9,4])),(9,(.lasso [2] [9,4,5,11] [7] [0,1,8])),(10,(.lasso [2,3] [10,5,11] [7] [0,1,8]))])),(10,(.lasso [] [2,3,4,1] [] [7,0,6,10,5])),(11,(.lasso [] [2,3,4,1] [7] [0,6,11]))])),(2,(.lasso [] [2,3,4] [7] [0,1,8])),(3,(.lasso [2] [3,4] [7] [0,1,8])),(6,(.lasso [] [2,3,4,6] [7] [0,1,8])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,4])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,9,4])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7] [0,1,8])),(10,(.lasso [2,3] [4,10] [7] [0,1,8])),(11,(.lasso [] [2,9,4,11,0,6] [] [7,1,8,3,10,5]))])),(1,(.lasso [] [2,3,4,5,11,0,6] [7] [1,8])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,8,4])),(5,(.branch 10 [(0,(.lasso [] [2,3,10,0,6] [] [7,1,8,5])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3,10])),(2,(.lasso [] [2,3,10] [] [7,0,1,8,5])),(3,(.lasso [2] [3,10] [] [7,0,1,8,5])),(6,(.lasso [] [2,3,10,6] [] [7,0,1,8,5])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3,10])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3,10])),(9,(.lasso [2] [3,10,9] [] [7,0,1,8,5])),(11,(.lasso [] [2,3,10,11,0,6] [] [7,1,8,5]))])),(6,(.branch 0 [(2,(.lasso [] [2,3,4,5,11,0] [7] [1,8,6])),(3,(.lasso [2] [3,4,5,11,0] [7] [1,8,6])),(4,(.lasso [2,3] [4,5,11,0] [7] [1,8,6])),(5,(.lasso [2,3,4] [5,11,0] [7] [1,8,6])),(7,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.lasso [] [2,3,4,1] [] [7,0])),(2,(.lasso [] [2,3,4] [7,0] [1,8,6])),(3,(.lasso [2] [3,4] [7,0] [1,8,6])),(6,(.lasso [] [2,3,4,6,1] [] [7,0])),(8,(.lasso [] [2,3,4,8] [] [7,0])),(9,(.lasso [2] [3,4,9] [7,0] [1,8,6])),(10,(.lasso [2,3] [4,10] [7,0] [1,8,6])),(11,(.lasso [] [2,9,4,11,0,6] [] [7,1,8,3,10,5]))])),(8,(.branch 4 [(0,(.lasso [] [2,9,4,0,6] [] [7,1,8,3,10,5])),(1,(.lasso [] [2,9,4,1] [] [7,0,8,3,10,5])),(2,(.lasso [] [2,3,4] [7,0] [1,8,6])),(3,(.lasso [2] [3,4] [7,0] [1,8,6])),(6,(.lasso [] [2,9,4,6,1] [] [7,0,8,3,10,5])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,4])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,9,4])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7,0] [1,8,6])),(10,(.lasso [2,3] [4,10] [7,0] [1,8,6])),(11,(.lasso [] [2,9,4,11,0,6] [] [7,1,8,3,10,5]))])),(9,(.lasso [2] [3,4,5,11,0,9] [7] [1,8,6])),(10,(.lasso [2,3] [4,5,11,0,10] [7] [1,8,6])),(11,(.lasso [2,3,4,5] [11,0] [7] [1,8,6]))])),(7,(.lasso [] [2,3,4,5,11,0,6] [] [7,1,8])),(9,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,8,9,4])),(10,(.branch 3 [(0,(.lasso [] [2,3,0,6] [] [7,1,8,10,4,5])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3])),(2,(.lasso [] [2,3] [] [7,0,1,8,10,4,5])),(5,(.lasso [] [2,3,5,11,0,6] [] [7,1,8,10,4])),(6,(.lasso [] [2,3,6] [] [7,0,1,8,10,4,5])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3])),(9,(.lasso [2] [3,9] [] [7,0,1,8,10,4,5])),(11,(.lasso [] [2,3,11,0,6] [] [7,1,8,10,4,5]))])),(11,(.branch 10 [(0,(.lasso [] [2,3,10,0,6] [] [7,1,8,11])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3,10])),(2,(.lasso [] [2,3,10] [7] [0,1,8,11])),(3,(.lasso [2] [3,10] [7] [0,1,8,11])),(6,(.lasso [] [2,3,10,6] [7] [0,1,8,11])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3,10])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3,10])),(9,(.lasso [2] [3,10,9] [7] [0,1,8,11])),(11,(.branch 3 [(0,(.lasso [] [2,3,0,6] [] [7,1,8,11])),(1,(.lasso [] [2,9,4,5,11,0,6] [7] [1,8,3])),(2,(.lasso [] [2,3] [7] [0,1,8,11])),(5,(.branch 4 [(0,(.lasso [] [2,3,4,0,6] [] [7,1,8,11])),(1,(.branch 5 [(0,(.lasso [] [2,3,5,0,6] [] [7,1,8,11])),(1,(.branch 6 [(0,(.lasso [] [2,3,4,5,1] [7] [0,6])),(3,(.lasso [] [2,9,4,5,1] [7] [0,6,3,10,11])),(4,(.lasso [] [2,3,10,5,1] [] [7,0,6,4])),(5,(.lasso [] [2,3,4,1] [] [7,0,6,5])),(7,(.lasso [] [2,3,4,5,1] [] [7,0,6])),(8,(.lasso [] [2,3,4,5,1] [7] [0,6,8,11])),(9,(.lasso [] [2,3,10,5,1] [] [7,0,6,9,4])),(10,(.lasso [] [2,3,4,5,1] [7] [0,6,10,11])),(11,(.lasso [] [2,3,4,5,1] [7] [0,6,11]))])),(2,(.lasso [] [2,3,4,5] [7] [0,1,8,11])),(3,(.lasso [2] [3,4,5] [7] [0,1,8,11])),(4,(.lasso [2,3] [4,5] [7] [0,1,8,11])),(6,(.lasso [] [2,3,4,5,6] [7] [0,1,8,11])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,5,8] [7] [0,1])),(3,(.lasso [] [2,9,4,5,8] [7] [0,1,3,10,11])),(4,(.lasso [] [2,3,10,5,8] [] [7,0,1,4])),(5,(.lasso [] [2,3,10,11,0,6] [] [7,1,5])),(6,(.lasso [] [2,3,4,5,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,5,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,8] [] [7,0,1,9,4])),(10,(.lasso [] [2,3,4,5,8] [7] [0,1,10,11])),(11,(.lasso [] [2,3,4,5,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,5,9] [7] [0,1,8,11])),(10,(.lasso [2,3] [4,5,10] [7] [0,1,8,11]))])),(2,(.lasso [] [2,3,4] [7] [0,1,8,11])),(3,(.lasso [2] [3,4] [7] [0,1,8,11])),(6,(.lasso [] [2,3,4,6] [7] [0,1,8,11])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,4])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,11,0,6] [] [7,1,9,4])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7] [0,1,8,11])),(10,(.lasso [2,3] [4,10] [7] [0,1,8,11])),(11,(.lasso [] [2,9,4,11,0,6] [] [7,1,8,3,10,5]))])),(6,(.lasso [] [2,3,6] [7] [0,1,8,11])),(7,(.lasso [] [2,9,4,5,11,0,6] [] [7,1,8,3])),(8,(.lasso [] [2,9,4,5,11,0,6] [7,1] [8,3])),(9,(.lasso [2] [3,9] [7] [0,1,8,11])),(11,(.branch 4 [(0,(.lasso [] [2,3,4,0,6] [] [7,1,8,11])),(1,(.branch 5 [(0,(.lasso [] [2,3,4,5,0,6] [] [7,1,8,11])),(1,(.branch 6 [(0,(.lasso [] [2,3,4,5,1] [7] [0,6])),(3,(.lasso [] [2,9,4,5,1] [7] [0,6,3,10,11])),(4,(.lasso [] [2,3,10,5,1] [] [7,0,6,4])),(5,(.lasso [] [2,3,4,1] [] [7,0,6,5])),(7,(.lasso [] [2,3,4,5,1] [] [7,0,6])),(8,(.lasso [] [2,3,4,5,1] [7] [0,6,8,11])),(9,(.lasso [] [2,3,10,5,1] [] [7,0,6,9,4])),(10,(.lasso [] [2,3,4,5,1] [7] [0,6,10,11])),(11,(.lasso [] [2,3,4,5,1] [7] [0,6,11]))])),(2,(.lasso [] [2,3,4,5] [7] [0,1,8,11])),(3,(.lasso [2] [3,4,5] [7] [0,1,8,11])),(4,(.lasso [2,3] [4,5] [7] [0,1,8,11])),(6,(.lasso [] [2,3,4,5,6] [7] [0,1,8,11])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,5,8] [7] [0,1])),(3,(.lasso [] [2,9,4,5,8] [7] [0,1,3,10,11])),(4,(.lasso [] [2,3,10,5,8] [] [7,0,1,4])),(5,(.lasso [] [2,3,11,0,6] [] [7,1,5])),(6,(.lasso [] [2,3,4,5,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,5,8] [] [7,0,1])),(9,(.lasso [] [2,3,10,5,8] [] [7,0,1,9,4])),(10,(.lasso [] [2,3,4,5,8] [7] [0,1,10,11])),(11,(.lasso [] [2,3,4,5,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,5,9] [7] [0,1,8,11])),(10,(.lasso [2,3] [4,5,10] [7] [0,1,8,11]))])),(2,(.lasso [] [2,3,4] [7] [0,1,8,11])),(3,(.lasso [2] [3,4] [7] [0,1,8,11])),(6,(.lasso [] [2,3,4,6] [7] [0,1,8,11])),(8,(.branch 1 [(0,(.lasso [] [2,3,4,8] [7] [0,1])),(3,(.lasso [] [2,9,4,8] [] [7,0,1,3,10,5])),(4,(.lasso [] [2,3,11,0,6] [] [7,1,4,5])),(5,(.lasso [] [2,3,4,8] [] [7,0,1,5])),(6,(.lasso [] [2,3,4,8] [7,0] [1,6])),(7,(.lasso [] [2,3,4,8] [] [7,0,1])),(9,(.lasso [] [2,3,11,0,6] [] [7,1,9,4,5])),(10,(.lasso [] [2,3,4,8] [] [7,0,1,10,5])),(11,(.lasso [] [2,3,4,8] [7] [0,1,11]))])),(9,(.lasso [2] [3,4,9] [7] [0,1,8,11])),(10,(.lasso [2,3] [4,10] [7] [0,1,8,11])),(11,(.lasso [] [2,9,4,11,0,6] [] [7,1,8,3,10,5]))]))]))]))])),(8,(.branch 1 [(0,(.lasso [] [2,8] [7] [0,1])),(3,(.lasso [] [2,8] [] [7,0,1,3,4,5])),(4,(.lasso [] [2,8] [] [7,0,1,4,5])),(5,(.lasso [] [2,8] [] [7,0,1,5])),(6,(.lasso [] [2,8] [7,0] [1,6])),(7,(.lasso [] [2,8] [] [7,0,1])),(9,(.lasso [] [2,8] [] [7,0,1,9,3,4,5])),(10,(.lasso [] [2,8] [] [7,0,1,10,4,5])),(11,(.lasso [] [2,8] [7] [0,1,11]))])),(10,(.lasso [] [2,10,5,11,0,6] [] [7,1,8,3,4])),(11,(.lasso [] [2,11,0,6] [] [7,1,8,3,4,5]))])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_tree : chkTree refTree [] = true := by decide +kernel

theorem mem_of_memL {xs : List ℕ} {y : ℕ} (h : memL xs y = true) : y ∈ xs := by
  unfold memL at h
  rw [List.any_eq_true] at h
  let ⟨z, hz, heq⟩ := h
  have hze : z = y := beq_iff_eq.mp heq
  subst hze
  exact hz

theorem memL_of_mem {xs : List ℕ} {y : ℕ} (h : y ∈ xs) : memL xs y = true := by
  unfold memL
  rw [List.any_eq_true]
  exact ⟨y, h, beq_self_eq_true y⟩

theorem walk_reduce (stem cyc : List ℕ) (hpos : 0 < cyc.length) (i : ℕ) :
    ∃ r, r < stem.length + cyc.length ∧
      walk stem cyc i = walk stem cyc r ∧
      walk stem cyc (i + 1) = walk stem cyc (r + 1) := by
  by_cases hi : i < stem.length
  · refine ⟨i, by omega, rfl, rfl⟩
  · let r := stem.length + (i - stem.length) % cyc.length
    have hlt : (i - stem.length) % cyc.length < cyc.length := Nat.mod_lt _ hpos
    refine ⟨r, by omega, ?_, ?_⟩
    · unfold walk
      have h1 : ¬ (i < stem.length) := hi
      have h2 : ¬ (r < stem.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub : r - stem.length = (i - stem.length) % cyc.length := by omega
      rw [hsub, Nat.mod_mod]
    · unfold walk
      have h1 : ¬ (i + 1 < stem.length) := by omega
      have h2 : ¬ (r + 1 < stem.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub1 : i + 1 - stem.length = (i - stem.length) + 1 := by omega
      have hsub2 : r + 1 - stem.length = (i - stem.length) % cyc.length + 1 := by omega
      rw [hsub1, hsub2, Nat.mod_add_mod]

def AddedOk (M : List (List ℕ)) (added : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ added, e.2 ∈ M.getD e.1 []

theorem hasArc_sound (M : List (List ℕ))
    (hsub : ∀ v, v < nV → ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (added : List (ℕ × ℕ)) (hadd : AddedOk M added)
    {a b : ℕ} (h : hasArc added a b = true) : b ∈ M.getD a [] := by
  unfold hasArc at h
  rw [Bool.or_eq_true] at h
  cases h with
  | inl hN =>
    have hbN : b ∈ N0.getD a [] := mem_of_memL hN
    have ha : a < nV := by
      by_cases hlt : a < nV
      · exact hlt
      · have hlen : N0.length = nV := by decide
        have hem : N0.getD a [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        rw [hem] at hbN
        cases hbN
    exact hsub a ha b hbN
  | inr hA =>
    rw [List.any_eq_true] at hA
    let ⟨e, he, hcond⟩ := hA
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcond
    have hm := hadd e he
    rw [hcond.1, hcond.2] at hm
    exact hm

theorem chkLasso_sound (M : List (List ℕ))
    (hsub : ∀ v, v < nV → ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (added : List (ℕ × ℕ)) (hadd : AddedOk M added)
    (sp cp sq cq : List ℕ) (hchk : chkLasso added sp cp sq cq = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold chkLasso at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hcp, hcq⟩, hp0⟩, hq0⟩, hsp⟩, hsq⟩, hdisj⟩
  have hcp_pos : 0 < cp.length := of_decide_eq_true hcp
  have hcq_pos : 0 < cq.length := of_decide_eq_true hcq
  refine ⟨walk sp cp, walk sq cq, beq_iff_eq.mp hp0, beq_iff_eq.mp hq0, ?_, ?_⟩
  · intro i
    constructor
    · let ⟨r, hr, h1, h2⟩ := walk_reduce sp cp hcp_pos i
      rw [h1, h2]
      exact hasArc_sound M hsub added hadd (List.all_eq_true.mp hsp r (List.mem_range.mpr hr))
    · let ⟨r, hr, h1, h2⟩ := walk_reduce sq cq hcq_pos i
      rw [h1, h2]
      exact hasArc_sound M hsub added hadd (List.all_eq_true.mp hsq r (List.mem_range.mpr hr))
  · intro i j
    let ⟨ri, hri, hi1, _⟩ := walk_reduce sp cp hcp_pos i
    let ⟨rj, hrj, hj1, _⟩ := walk_reduce sq cq hcq_pos j
    rw [hi1, hj1]
    have h1 := List.all_eq_true.mp hdisj ri (List.mem_range.mpr hri)
    have h2 := List.all_eq_true.mp h1 rj (List.mem_range.mpr hrj)
    exact bne_iff_ne.mp h2

mutual
theorem chkTree_sound (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < nV → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ (t : DTree) (added : List (ℕ × ℕ)),
      AddedOk M added → chkTree t added = true →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  | .lasso sp cp sq cq, added, hadd, hchk =>
      chkLasso_sound M (fun v hv => (hM v hv).1) added hadd sp cp sq cq hchk
  | .branch x kids, added, hadd, hchk => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hx_lt_b, hkn_lt_b⟩, hall_w⟩, hkids⟩
      have hx : x < nV := of_decide_eq_true hx_lt_b
      have hkn_lt : (knownNbrs added x).length < 3 := of_decide_eq_true hkn_lt_b
      have hcard_kn : (knownNbrs added x).toFinset.card < 3 :=
        Nat.lt_of_le_of_lt (List.toFinset_card_le _) hkn_lt
      have hcard_M : 3 ≤ (M.getD x []).toFinset.card := (hM x hx).2.2
      have hex_new : ∃ w, w ∈ M.getD x [] ∧ w ∉ knownNbrs added x := by
        apply Classical.byContradiction
        intro hno
        have hsub_fs : (M.getD x []).toFinset ⊆ (knownNbrs added x).toFinset := by
          intro w hw
          rw [List.mem_toFinset] at hw ⊢
          apply Classical.byContradiction
          intro hnot
          exact hno ⟨w, hw, hnot⟩
        have hle := Finset.card_le_card hsub_fs
        omega
      let ⟨w, hwM, hw_not_kn⟩ := hex_new
      have hw_bd := (hM x hx).2.1 w hwM
      have h1 := List.all_eq_true.mp hall_w w (List.mem_range.mpr hw_bd.1)
      rw [Bool.or_eq_true, Bool.or_eq_true] at h1
      have h_in_kids : kids.any (fun kw => kw.1 == w) = true := by
        cases h1 with
        | inl h12 =>
          cases h12 with
          | inl heq => exact absurd (beq_iff_eq.mp heq) hw_bd.2
          | inr hkn => exact absurd (mem_of_memL hkn) hw_not_kn
        | inr hk => exact hk
      have hadd' : AddedOk M ((x, w) :: added) := by
        intro e he
        cases he with
        | head => exact hwM
        | tail _ htl => exact hadd e htl
      exact chkKids_sound M hM x added kids w hadd' h_in_kids hkids

theorem chkKids_sound (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < nV → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (x : ℕ) (added : List (ℕ × ℕ)) :
    ∀ (kids : List (ℕ × DTree)) (w : ℕ),
      AddedOk M ((x, w) :: added) →
      kids.any (fun kw => kw.1 == w) = true →
      chkKids x added kids = true →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  | [], _, _, hany, _ => by simp at hany
  | (w0, sub) :: rest, w, hadd', hany, hchk => by
      simp only [chkKids, Bool.and_eq_true] at hchk
      simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hany
      cases hany with
      | inl heq =>
        subst heq
        exact chkTree_sound M hM sub ((x, w0) :: added) hadd' hchk.1
      | inr htl =>
        exact chkKids_sound M hM x added rest w hadd' htl hchk.2
end

theorem main_aux :
    let N : List (List ℕ) := N0
    ∀ M : List (List ℕ), M.length = 12 →
      (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact chkTree_sound M hM refTree [] (fun _ h => by cases h) h_tree

end PEqualNP.Outside.L_lib_28851

theorem PEqualNP.Outside.L_lib_28851 :
    let N : List (List ℕ) := [[1, 6], [2, 8], [3, 9], [4, 10], [5, 7], [7, 11], [1, 2], [0, 1], [2, 3], [3, 4], [4, 5], [0, 7]]
    ∀ M : List (List ℕ), M.length = 12 →
      (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_28851.main_aux
