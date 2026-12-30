import Cone.Pattern

namespace HexMesh.Cone
noncomputable section

namespace Test
variable (e : Test)

def face (a b c d : H) := e.quad (dropH a) (dropH b) (dropH c) (dropH d)
def tri (r b o : H) :=
  let x := r + o
  let y := (2:ℝ) • b + o
  let z := b + (2:ℝ) • o
  let p := (21:ℝ) • r + (14:ℝ) • b + (13:ℝ) • o
  let q := (15:ℝ) • r + (10:ℝ) • b + (23:ℝ) • o
  e.face r b y p + e.face x q z o + e.face r p q x + e.face p y z q

def band (a b o x y u : H) :=
  let h := (2:ℝ) • b + o
  let j := b + (2:ℝ) • o
  let l := a + o
  let v := (2:ℝ) • y + u
  let w := y + (2:ℝ) • u
  let t := x + u
  e.face a b y x + e.face b h v y + e.face h j w v +
    e.face j o u w + e.face o l t u + e.face l a x t

def disk (u : Args) (a b c d o : H) :=
  e.face a b c d + e.tri c (u.m.val • (u.k.val • b)) (u.m.val • o) -
    e.tri c (u.m.val • (u.s.val • d)) (u.m.val • o) + e.tri a (u.s.val • d) o

def strips (k : ℝ) (a b o x y u : H) :=
  let t := a+b+o
  e.band a (k • b) o x (k • y) u +
    e.band x (k • y) u ((12:ℝ) • a + t) (k • ((12:ℝ) • b + t)) ((12:ℝ) • o + t)

lemma tri_scale (r b o : H) {s : ℝ} (h : 0 < s) :
    e.tri (s • r) (s • b) (s • o) = e.tri r b o := by
  simp only [tri,face,smul_comm (2:ℝ) s,smul_comm (21:ℝ) s,smul_comm (14:ℝ) s,
    smul_comm (13:ℝ) s,smul_comm (15:ℝ) s,smul_comm (10:ℝ) s,
    smul_comm (23:ℝ) s,← smul_add,drop_scale _ h]

lemma strips_scale (k : ℝ) (a b o x y u : H) {s : ℝ} (h : 0 < s) :
    e.strips k a b o (s • x) (s • y) (s • u) = e.strips k a b o x y u := by
  simp only [strips,band,face,smul_comm k s,smul_comm (2:ℝ) s,← smul_add,drop_scale _ h]
end Test

namespace Pattern
variable (u : Args) (G : Chart) (e : Test)

lemma add (a b : R) : imageRow u G (plus a b) = imageRow u G a + imageRow u G b := by
  have t : u.vec (plus a b) = u.vec a + u.vec b := by
    funext i; fin_cases i <;> simp [Args.vec,plus]
  rw [imageRow,t,map_add]; rfl

lemma mul (s : P) (a : R) : imageRow u G (sc s a) = u.eval s • imageRow u G a := by
  have t : u.vec (sc s a) = u.eval s • u.vec a := by
    funext i; fin_cases i <;> simp [Args.vec,sc]
  rw [imageRow,t,map_smul]; rfl

lemma diff (a b : R) : imageRow u G (sub a b) = imageRow u G a - imageRow u G b := by
  simp [sub,add,mul,sub_eq_add_neg]

lemma split (l r : List (Leaf R)) :
    emit (imageRow u G) e (l ++ r) = emit (imageRow u G) e l + emit (imageRow u G) e r := by
  simp [emit]

lemma singleton (s : ℤ) (a b c d : R) :
    emit (imageRow u G) e [⟨s,a,b,c,d⟩] =
    s * e.face (imageRow u G a) (imageRow u G b) (imageRow u G c) (imageRow u G d) := by
  simp [emit,Leaf.read,Test.face]

lemma read_tri (s : ℤ) (a b o : R) :
    emit (imageRow u G) e (tri s a b o) =
    s * e.tri (imageRow u G a) (imageRow u G b) (imageRow u G o) := by
  simp [emit,tri,triPt,Leaf.read,add,mul,Test.tri,Test.face,mul_add,add_assoc]

lemma read_band (s : ℤ) (a b o x y v : R) :
    emit (imageRow u G) e (band s a b o x y v) =
    s * e.band (imageRow u G a) (imageRow u G b) (imageRow u G o)
               (imageRow u G x) (imageRow u G y) (imageRow u G v) := by
  simp [emit,band,Leaf.read,add,mul,Test.band,Test.face,mul_add,add_assoc]

lemma read_disk (s : ℤ) (a b c d o : R) :
    emit (imageRow u G) e (disk s a b c d o) =
    s * e.disk u (imageRow u G a) (imageRow u G b) (imageRow u G c) (imageRow u G d) (imageRow u G o) := by
  simp only [disk,split,singleton,read_tri,mul,k,l,m,Test.disk,Args.one_code,Args.factor_2,Args.factor_3,Args.factor_11]
  ring

lemma read_strips (s : ℤ) (a b o : R) :
    emit (imageRow u G) e (strips s a b o) =
    s * e.strips u.k.val (imageRow u G A) (imageRow u G B) (imageRow u G O)
                  (imageRow u G a) (imageRow u G b) (imageRow u G o) := by
  simp [strips,split,read_band,mid,mul,add,k,Test.strips,T0,mul_add]

@[simp] lemma atA : imageRow u G A = G (hom a0) := by
  unfold imageRow; congr 1
  funext i; fin_cases i <;> simp [A,Args.vec,hom,a0]
@[simp] lemma atB : imageRow u G B = G (hom b0) := by
  unfold imageRow; congr 1
  funext i; fin_cases i <;> simp [B,Args.vec,hom,b0]
@[simp] lemma atC : imageRow u G C = G (hom c0) := by
  unfold imageRow; congr 1
  funext i; fin_cases i <;> simp [C,Args.vec,hom,c0]
@[simp] lemma atD : imageRow u G D = G (hom d0) := by
  unfold imageRow; congr 1
  funext i; fin_cases i <;> simp [D,Args.vec,hom,d0]
@[simp] lemma atO : imageRow u G O = G (hom o0) := by
  unfold imageRow; congr 1
  funext i; fin_cases i <;> simp [O,Args.vec,hom,o0]
end Pattern
end
end HexMesh.Cone
