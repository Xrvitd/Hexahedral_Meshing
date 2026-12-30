import Cone.Slip
/-! The boundary formulas, including their signs, are short enough to write directly.
    The generated Start lists only identify positions in the three tables. -/
namespace HexMesh.Cone.Pattern
open HexMesh.Cone

def plus (a b : R) : R :=
  ⟨combine a.x b.x,combine a.y b.y,combine a.z b.z,combine a.w b.w⟩
def sc (k : P) (a : R) : R := ⟨times k a.x,times k a.y,times k a.z,times k a.w⟩
def sub (a b : R) := plus a (sc (K (-1)) b)
def triPt (r b o : R) (i j l : ℤ) :=
  plus (plus (sc (K i) r) (sc (K j) b)) (sc (K l) o)

def tri (s : ℤ) (r b o : R) : List (Leaf R) :=
  let x := plus r o
  let y := plus (sc (K 2) b) o
  let z := plus b (sc (K 2) o)
  let p := triPt r b o 21 14 13
  let q := triPt r b o 15 10 23
  [⟨s,r,b,y,p⟩,⟨s,x,q,z,o⟩,⟨s,r,p,q,x⟩,⟨s,p,y,z,q⟩]

def band (s : ℤ) (a b o x y u : R) : List (Leaf R) :=
  let h := plus (sc (K 2) b) o
  let j := plus b (sc (K 2) o)
  let l := plus a o
  let v := plus (sc (K 2) y) u
  let w := plus y (sc (K 2) u)
  let t := plus x u
  [⟨s,a,b,y,x⟩,⟨s,b,h,v,y⟩,⟨s,h,j,w,v⟩,⟨s,j,o,u,w⟩,⟨s,o,l,t,u⟩,⟨s,l,a,x,t⟩]

def A : R := ⟨K 0,K 0,K 0,K 1⟩
def B : R := ⟨K 1,K 0,K 0,K 1⟩
def C : R := ⟨K 1,K 1,K 0,K 1⟩
def D : R := ⟨K 0,K 1,K 0,K 1⟩
def O : R := ⟨K 0,K 0,K 1,K 1⟩
def k : P := [⟨1,1⟩]
def l : P := [⟨2,1⟩]
def m : P := [⟨10,1⟩]
def z : P := [⟨16,1⟩]
def y : P := [⟨4,1⟩]
def n : P := [⟨6,1⟩]
def j : P := [⟨12,1⟩]
def t : P := [⟨18,1⟩]

def disk (s : ℤ) (a b c d o : R) : List (Leaf R) :=
  [⟨s,a,b,c,d⟩] ++ tri s c (sc m (sc k b)) (sc m o) ++
    tri (-s) c (sc m (sc l d)) (sc m o) ++ tri s a (sc l d) o

def P0 := plus (plus (plus (plus A B) C) D) O
def E := plus A (sc m P0)
def F := plus B P0
def core : List (Leaf R) :=
  [⟨1,A,B,C,D⟩] ++ tri 1 (sc z C) (sc m (sc k B)) O ++
    tri (-1) (sc z C) (sc k D) O ++ tri 1 A (sc k D) O ++
    disk (-1) A (sc m B) (sc m F) E O

def T0 := plus (plus A B) O
def U := plus (plus (sc (minus n y) A) (sc (minus j y) B)) (sc (minus t y) O)
def dep := times (K 4) (combine (combine (combine (combine (K 1) y) n) j) t)
def L := plus (sub D U) (sc dep T0)
def mid (v : R) := plus (sc (K 12) v) T0
def rootD := plus U (sc dep T0)
def edge (v : R) := plus (sc (K 24) (sc dep v)) L

def strips (s : ℤ) (x b o : R) : List (Leaf R) :=
  band s A (sc k B) O x (sc k b) o ++
  band s x (sc k b) o (mid A) (sc k (mid B)) (mid O)

def wing : List (Leaf R) :=
  disk 1 A B C D O ++
  disk (-1) (mid A) (mid B) (mid (plus (sub B A) rootD)) (mid rootD) (mid O) ++
  strips (-1) (edge A) (edge B) (edge O)

def near (v : R) := plus (sc (K 24) v) (plus T0 (sub D A))
def far (v : R) := plus (sc (K 24) v) (sub T0 (sc m (sub D A)))
def belt : List (Leaf R) :=
  strips 1 (near A) (near B) (near O) ++ strips (-1) (far A) (far B) (far O)
end HexMesh.Cone.Pattern
