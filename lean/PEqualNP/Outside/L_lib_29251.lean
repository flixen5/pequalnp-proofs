import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29251

def N0 : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [3, 4], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10], [0, 1]]
def nV : ℕ := 21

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
  (walk sp cp 0 == 15) && (walk sq cq 0 == 20) &&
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

def refTree : DTree := (.branch 4 [(0,(.lasso [15] [4,0,11,2,13] [] [20,1,3,14,5,6,17,7,8,9,10])),(1,(.branch 13 [(0,(.lasso [] [15,4,1,3] [20] [0,11,2,13])),(1,(.branch 12 [(0,(.lasso [] [15,4,1,2,3] [20] [0,11,12])),(3,(.lasso [15,4] [1,2,13] [20] [0,11,12,3,14,5,6,17,7,8,9,10])),(4,(.lasso [15] [4,5,6,17,8,10,0,12] [20] [1,2,13])),(5,(.lasso [] [15,4,1,2,3] [20] [0,11,12,5,6,17,7,8,9,10])),(6,(.lasso [] [15,4,1,2,3] [20] [0,11,12,6,17,7,8,9,10])),(7,(.lasso [] [15,4,1,2,3] [20] [0,11,12,7,8,9,10])),(8,(.lasso [] [15,4,1,2,3] [20] [0,11,12,8,9,10])),(9,(.lasso [] [15,4,1,2,3] [20] [0,11,12,9,10])),(10,(.lasso [] [15,4,1,2,3] [20] [0,11,12,10])),(11,(.lasso [] [15,4,1,2,3] [20,0] [11,12])),(13,(.branch 2 [(0,(.lasso [] [15,4,1,3] [20] [0,11,2])),(1,(.lasso [15,4] [1,2] [20] [0,11,12,13,3,14,5,6,17,7,8,9,10])),(4,(.lasso [15] [4,1,2] [20] [0,11,12,13,3,14,5,6,17,7,8,9,10])),(5,(.lasso [] [15,4,1,3] [20] [0,11,2,5,6,17,7,8,9,10])),(6,(.lasso [] [15,4,1,3] [20] [0,11,2,6,17,7,8,9,10])),(7,(.lasso [] [15,4,1,3] [20] [0,11,2,7,8,9,10])),(8,(.lasso [] [15,4,1,3] [20] [0,11,2,8,9,10])),(9,(.lasso [] [15,4,1,3] [20] [0,11,2,9,10])),(10,(.lasso [] [15,4,1,3] [20] [0,11,2,10])),(11,(.lasso [15,4] [1,2,11] [20] [0,12,13,3,14,5,6,17,7,8,9,10])),(12,(.lasso [] [15,4,1,3] [20,0,11] [2,12])),(14,(.lasso [] [15,4,1,3] [20] [0,11,2,14,5,6,17,7,8,9,10])),(15,(.lasso [] [15,4,1,2] [20] [0,11,12,13,3,14,5,6,17,7,8,9,10])),(16,(.lasso [] [15,4,1,3] [20] [0,11,2,16,6,17,7,8,9,10])),(17,(.lasso [] [15,4,1,3] [20] [0,11,2,17,7,8,9,10])),(18,(.lasso [] [15,4,1,3] [20] [0,11,2,18,7,8,9,10])),(19,(.lasso [] [15,4,1,3] [20] [0,11,2,19])),(20,(.lasso [] [15,4,1,3] [] [20,0,11,2]))])),(14,(.lasso [] [15,4,1,2,3] [20] [0,11,12,14,5,6,17,7,8,9,10])),(15,(.lasso [] [15,4,5,6,17,8,10,0,12] [20] [1,2,13])),(16,(.lasso [] [15,4,1,2,3] [20] [0,11,12,16,6,17,7,8,9,10])),(17,(.lasso [] [15,4,1,2,3] [20] [0,11,12,17,7,8,9,10])),(18,(.lasso [] [15,4,1,2,3] [20] [0,11,12,18,7,8,9,10])),(19,(.lasso [] [15,4,1,2,3] [20] [0,11,12,19])),(20,(.lasso [] [15,4,1,2,3] [] [20,0,11,12]))])),(2,(.lasso [] [15,4,1,3] [20,0,11] [2,13])),(5,(.lasso [] [15,4,1,3] [20] [0,11,2,13,5,6,17,7,8,9,10])),(6,(.lasso [] [15,4,1,3] [20] [0,11,2,13,6,17,7,8,9,10])),(7,(.lasso [] [15,4,1,3] [20] [0,11,2,13,7,8,9,10])),(8,(.lasso [] [15,4,1,3] [20] [0,11,2,13,8,9,10])),(9,(.lasso [] [15,4,1,3] [20] [0,11,2,13,9,10])),(10,(.lasso [] [15,4,1,3] [20] [0,11,2,13,10])),(11,(.lasso [] [15,4,1,3] [20,0] [11,2,13])),(12,(.lasso [] [15,4,1,3] [20,0,11] [2,13,12])),(14,(.lasso [] [15,4,1,3] [20] [0,11,2,13,14,5,6,17,7,8,9,10])),(15,(.lasso [] [15,5,6,17,7,8,9,10,0,11,2,13] [20] [1,3,14,4])),(16,(.lasso [] [15,4,1,3] [20] [0,11,2,13,16,6,17,7,8,9,10])),(17,(.lasso [] [15,4,1,3] [20] [0,11,2,13,17,7,8,9,10])),(18,(.lasso [] [15,4,1,3] [20] [0,11,2,13,18,7,8,9,10])),(19,(.lasso [] [15,4,1,3] [20] [0,11,2,13,19])),(20,(.lasso [] [15,4,1,3] [] [20,0,11,2,13]))])),(2,(.lasso [15] [4,2,13] [20] [0,11,1,3,14,5,6,17,7,8,9,10])),(3,(.branch 2 [(0,(.lasso [] [15,4,3] [20] [0,11,1,2])),(1,(.lasso [] [15,4,3] [20,0,11] [1,2])),(4,(.branch 13 [(0,(.lasso [] [15,4,3] [20] [0,11,1,2,13])),(1,(.lasso [] [15,4,3] [20,0,11] [1,2,13])),(2,(.lasso [] [15,4,3] [20,0,11,1] [2,13])),(5,(.lasso [] [15,4,3] [20] [0,11,1,2,13,5,6,17,7,8,9,10])),(6,(.lasso [] [15,4,3] [20] [0,11,1,2,13,6,17,7,8,9,10])),(7,(.lasso [] [15,4,3] [20] [0,11,1,2,13,7,8,9,10])),(8,(.lasso [] [15,4,3] [20] [0,11,1,2,13,8,9,10])),(9,(.lasso [] [15,4,3] [20] [0,11,1,2,13,9,10])),(10,(.lasso [] [15,4,3] [20] [0,11,1,2,13,10])),(11,(.lasso [] [15,4,3] [20,0] [11,1,2,13])),(12,(.lasso [] [15,4,3] [20,0,11] [1,2,13,12])),(14,(.lasso [] [15,4,3] [20] [0,11,1,2,13,14,5,6,17,7,8,9,10])),(15,(.lasso [] [15,5,6,17,7,8,9,10,0,11,2,13] [20,1] [3,14,4])),(16,(.lasso [] [15,4,3] [20] [0,11,1,2,13,16,6,17,7,8,9,10])),(17,(.lasso [] [15,4,3] [20] [0,11,1,2,13,17,7,8,9,10])),(18,(.lasso [] [15,4,3] [20] [0,11,1,2,13,18,7,8,9,10])),(19,(.lasso [] [15,4,3] [20] [0,11,1,2,13,19])),(20,(.lasso [] [15,4,3] [] [20,0,11,1,2,13]))])),(5,(.lasso [] [15,4,3] [20] [0,11,1,2,5,6,17,7,8,9,10])),(6,(.lasso [] [15,4,3] [20] [0,11,1,2,6,17,7,8,9,10])),(7,(.lasso [] [15,4,3] [20] [0,11,1,2,7,8,9,10])),(8,(.lasso [] [15,4,3] [20] [0,11,1,2,8,9,10])),(9,(.lasso [] [15,4,3] [20] [0,11,1,2,9,10])),(10,(.lasso [] [15,4,3] [20] [0,11,1,2,10])),(11,(.lasso [] [15,4,3] [20,0] [11,1,2])),(12,(.lasso [] [15,4,3] [20,0,11] [1,2,12])),(14,(.lasso [] [15,4,3] [20] [0,11,1,2,14,5,6,17,7,8,9,10])),(15,(.lasso [] [15,5,6,17,8,10,0,11,2] [20,1] [3,14,4])),(16,(.lasso [] [15,4,3] [20] [0,11,1,2,16,6,17,7,8,9,10])),(17,(.lasso [] [15,4,3] [20] [0,11,1,2,17,7,8,9,10])),(18,(.lasso [] [15,4,3] [20] [0,11,1,2,18,7,8,9,10])),(19,(.lasso [] [15,4,3] [20] [0,11,1,2,19])),(20,(.lasso [] [15,4,3] [] [20,0,11,1,2]))])),(7,(.lasso [15] [4,7,9,19,0,11,2,13] [] [20,1,3,14,5,6,17,8,10])),(8,(.branch 18 [(0,(.lasso [15] [4,6,17,18,0,11,2,13] [] [20,1,3,14,5,16,7,8,9,10])),(1,(.lasso [15] [4,8,9,10,0,11,2,13] [20] [1,3,14,5,6,17,18])),(2,(.lasso [15] [4,6,17,18,2,13] [20] [0,11,1,3,14,5,16,7,8,9,10])),(3,(.lasso [] [15,5,6,18,3] [20] [0,11,1,2,13,4,8,9,10])),(4,(.lasso [15] [4,6,17,18] [20] [0,11,1,2,3,14,5,16,7,8,9,10])),(5,(.lasso [15] [5,6,17,18] [20] [0,11,1,2,3,14,4,8,9,10])),(6,(.lasso [15,4] [6,17,18] [20] [0,11,1,2,3,14,5,16,7,8,9,10])),(9,(.lasso [15] [4,6,17,18,9,19,0,11,2,13] [] [20,1,3,14,5,16,7,8,10])),(10,(.lasso [15] [4,8,9,19,0,11,2,13] [] [20,1,3,14,5,6,17,18,10])),(11,(.lasso [15] [4,6,17,18,11,2,13] [20] [0,12,1,3,14,5,16,7,8,9,10])),(12,(.lasso [15] [4,6,17,18,12,2,13] [20] [0,11,1,3,14,5,16,7,8,9,10])),(13,(.lasso [15] [4,6,18,13] [20] [0,11,1,2,3,14,5,16,7,8,9,10])),(14,(.lasso [15] [5,6,18,14] [20] [0,11,1,2,13,4,8,9,10])),(15,(.lasso [] [15,4,6,17,18] [20] [0,11,1,2,3,14,5,16,7,8,9,10])),(16,(.lasso [15,5] [6,18,16] [20] [0,11,1,2,3,14,4,8,9,10])),(17,(.lasso [15,4,6] [17,18] [20] [0,11,1,2,3,14,5,16,7,8,9,10])),(19,(.lasso [15] [4,6,18,19,0,11,2,13] [] [20,1,3,14,5,16,7,8,9,10])),(20,(.lasso [15] [4,8,9,10,0,11,2,13] [] [20,1,3,14,5,6,17,18]))])),(9,(.lasso [15] [4,9,19,0,11,2,13] [] [20,1,3,14,5,6,17,7,8,10])),(10,(.branch 8 [(0,(.lasso [15] [4,6,17,8,0,11,2,13] [] [20,1,3,14,5,16,7,9,10])),(1,(.lasso [15] [4,10,0,11,2,13] [20] [1,3,14,5,6,17,7,8])),(2,(.lasso [15] [4,6,17,8,2,13] [20] [0,11,1,3,14,5,16,7,9,10])),(3,(.lasso [15] [4,10,0,11,2,13] [20,1] [3,14,5,6,17,7,8])),(4,(.lasso [15] [4,6,17,8] [20] [0,11,1,2,3,14,5,16,7,9,10])),(5,(.lasso [15] [5,6,17,8] [20] [0,11,1,2,3,14,4,10])),(6,(.lasso [15,4] [6,17,8] [20] [0,11,1,2,3,14,5,16,7,9,10])),(7,(.lasso [15,5,16] [7,8] [20] [0,11,1,2,3,14,4,10])),(11,(.lasso [15] [4,6,17,8,11,2,13] [20] [0,12,1,3,14,5,16,7,9,10])),(12,(.lasso [15] [4,6,17,8,12,2,13] [20] [0,11,1,3,14,5,16,7,9,10])),(13,(.lasso [15] [4,6,17,8,13] [20] [0,11,1,2,3,14,5,16,7,9,10])),(14,(.lasso [15] [4,10,0,11,2,13] [20,1,3] [14,5,6,17,7,8])),(15,(.lasso [] [15,4,6,17,8] [20] [0,11,1,2,3,14,5,16,7,9,10])),(16,(.lasso [15,5] [16,7,8] [20] [0,11,1,2,3,14,4,10])),(17,(.lasso [15,4,6] [17,8] [20] [0,11,1,2,3,14,5,16,7,9,10])),(18,(.lasso [15,4,6] [18,8] [20] [0,11,1,2,3,14,5,16,7,9,10])),(19,(.lasso [15] [4,6,17,8,19,0,11,2,13] [] [20,1,3,14,5,16,7,9,10])),(20,(.lasso [15] [4,10,0,11,2,13] [] [20,1,3,14,5,6,17,7,8]))])),(11,(.lasso [15] [4,11,2,13] [20] [0,12,1,3,14,5,6,17,7,8,9,10])),(12,(.lasso [15] [4,12,2,13] [20] [0,11,1,3,14,5,6,17,7,8,9,10])),(13,(.lasso [15] [4,13] [20] [0,11,1,2,3,14,5,6,17,7,8,9,10])),(14,(.branch 13 [(0,(.lasso [15] [4,14] [20] [0,11,1,2,13])),(1,(.lasso [15] [4,14] [20,0,11] [1,2,13])),(2,(.lasso [15] [4,14] [20,0,11,1] [2,13])),(5,(.lasso [15] [4,14] [20] [0,11,1,2,13,5,6,17,7,8,9,10])),(6,(.lasso [15] [4,14] [20] [0,11,1,2,13,6,17,7,8,9,10])),(7,(.lasso [15] [4,14] [20] [0,11,1,2,13,7,8,9,10])),(8,(.lasso [15] [4,14] [20] [0,11,1,2,13,8,9,10])),(9,(.lasso [15] [4,14] [20] [0,11,1,2,13,9,10])),(10,(.lasso [15] [4,14] [20] [0,11,1,2,13,10])),(11,(.lasso [15] [4,14] [20,0] [11,1,2,13])),(12,(.lasso [15] [4,14] [20,0,11] [1,2,13,12])),(14,(.branch 3 [(0,(.lasso [15] [4,14] [20] [0,11,1,2,3])),(1,(.lasso [15] [4,14] [20,0,11] [1,2,3])),(2,(.lasso [15] [4,14] [20,0,11,1] [2,3])),(4,(.lasso [15] [5,16,7,9,19,0,11,2,13,14] [] [20,1,3,4,6,17,8,10])),(5,(.lasso [15] [4,14] [20] [0,11,1,2,3,5,6,17,7,8,9,10])),(6,(.lasso [15] [4,14] [20] [0,11,1,2,3,6,17,7,8,9,10])),(7,(.lasso [15] [4,14] [20] [0,11,1,2,3,7,8,9,10])),(8,(.lasso [15] [4,14] [20] [0,11,1,2,3,8,9,10])),(9,(.lasso [15] [4,14] [20] [0,11,1,2,3,9,10])),(10,(.lasso [15] [4,14] [20] [0,11,1,2,3,10])),(11,(.lasso [15] [4,14] [20,0] [11,1,2,3])),(12,(.lasso [15] [4,14] [20,0,11] [1,2,3,12])),(13,(.lasso [15] [4,14] [20,0,11,1,2] [3,13])),(16,(.lasso [15] [4,14] [20] [0,11,1,2,3,16,6,17,7,8,9,10])),(17,(.lasso [15] [4,14] [20] [0,11,1,2,3,17,7,8,9,10])),(18,(.lasso [15] [4,14] [20] [0,11,1,2,3,18,7,8,9,10])),(19,(.lasso [15] [4,14] [20] [0,11,1,2,3,19])),(20,(.lasso [15] [4,14] [] [20,0,11,1,2,3]))])),(15,(.lasso [] [15,5,6,17,7,8,9,10,0,11,2,13] [20,1,3] [14,4])),(16,(.lasso [15] [4,14] [20] [0,11,1,2,13,16,6,17,7,8,9,10])),(17,(.lasso [15] [4,14] [20] [0,11,1,2,13,17,7,8,9,10])),(18,(.lasso [15] [4,14] [20] [0,11,1,2,13,18,7,8,9,10])),(19,(.lasso [15] [4,14] [20] [0,11,1,2,13,19])),(20,(.lasso [15] [4,14] [] [20,0,11,1,2,13]))])),(15,(.lasso [] [15,4] [20] [0,11,1,2,3,14,5,6,17,7,8,9,10])),(16,(.lasso [15] [4,16,7,9,19,0,11,2,13] [] [20,1,3,14,5,6,17,8,10])),(17,(.lasso [15] [4,17,7,9,19,0,11,2,13] [] [20,1,3,14,5,6,18,8,10])),(18,(.lasso [15] [4,18,7,9,19,0,11,2,13] [] [20,1,3,14,5,6,17,8,10])),(19,(.lasso [15] [4,19,0,11,2,13] [] [20,1,3,14,5,6,17,7,8,9,10])),(20,(.branch 10 [(1,(.lasso [] [15,5,6,17,7,8,10,1,3] [] [20,0,11,2,13,4])),(2,(.lasso [15] [4,6,17,8,10,2,13] [20] [0,11,1,3,14,5,16,7,9,19])),(3,(.lasso [] [15,5,6,17,7,8,9,10,3] [] [20,0,11,1,2,13,4])),(4,(.lasso [15] [4,6,17,8,10] [20] [0,11,1,2,3,14,5,16,7,9,19])),(5,(.lasso [15] [5,6,17,7,8,9,10] [] [20,0,11,1,2,3,14,4])),(6,(.lasso [15,4] [6,17,8,10] [20] [0,11,1,2,3,14,5,16,7,9,19])),(7,(.lasso [15,5,6,17] [7,8,9,10] [] [20,0,11,1,2,3,14,4])),(8,(.lasso [15,4,6,17] [8,10] [20] [0,11,1,2,3,14,5,16,7,9,19])),(9,(.lasso [15,5,6,17,7,8] [9,10] [] [20,0,11,1,2,3,14,4])),(11,(.lasso [15] [4,6,17,8,10,11,2,13] [20] [0,12,1,3,14,5,16,7,9,19])),(12,(.lasso [15] [4,6,17,8,10,12,2,13] [20] [0,11,1,3,14,5,16,7,9,19])),(13,(.lasso [15] [4,6,17,8,10,13] [20] [0,11,1,2,3,14,5,16,7,9,19])),(14,(.lasso [15] [5,6,17,7,8,9,10,14] [] [20,0,11,1,2,13,4])),(15,(.lasso [] [15,4,6,17,8,10] [20] [0,11,1,2,3,14,5,16,7,9,19])),(16,(.lasso [15,5] [6,17,7,8,9,10,16] [] [20,0,11,1,2,3,14,4])),(17,(.lasso [15,4,6] [17,8,10] [20] [0,11,1,2,3,14,5,16,7,9,19])),(18,(.lasso [15,4,6,17] [8,10,18] [20] [0,11,1,2,3,14,5,16,7,9,19])),(19,(.lasso [15,5,6,17,7,8,9] [10,19] [] [20,0,11,1,2,3,14,4]))]))])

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
    ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 20 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 20 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 20 ∧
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
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 20 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact chkTree_sound M hM refTree [] (fun _ h => by cases h) h_tree

end PEqualNP.Outside.L_lib_29251

theorem PEqualNP.Outside.L_lib_29251 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [14, 15], [5, 6], [6, 16], [17, 18], [8, 9], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [3, 4], [4, 5, 15], [4, 5], [6, 7], [7, 8, 18], [7, 8], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 20 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_29251.main_aux
