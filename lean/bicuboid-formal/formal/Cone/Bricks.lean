import Cone.Chart

namespace HexMesh.Cone
noncomputable section

/-- A fragment certificate exposes just the number of cells and its current. -/
structure Brick where
  v : Corner → Space
  f : Walls
  frame : Frame f v

def Brick.fire (b : Brick) (e : Test) := ∑ s : Side, e.wall b.v b.f s
def Realizes (n : ℕ) (g : Test → ℤ) := ∃ b : Fin n → Brick, ∀ e, (∑ i, (b i).fire e) = g e

namespace Realizes
variable {n m : ℕ} {g h : Test → ℤ}

lemma pointwise (b : Realizes n g) (eq : ∀ e, g e = h e) : Realizes n h :=
  funext eq ▸ b

lemma add (b : Realizes n g) (c : Realizes m h) : Realizes (n+m) (fun e => g e + h e) := by
  obtain ⟨x,hx⟩ := b
  obtain ⟨y,hy⟩ := c
  refine ⟨Fin.append x y,fun e => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,hx,hy]

def atlas (b : Fin n → Brick) : Atlas (Fin n) where
  v i := (b i).v
  f i := (b i).f
  frame i := (b i).frame
  nbr _ _ := none
  paired := by simp

lemma proof (b : Realizes n g) : ∃ a : Atlas (Fin n), ∀ e, current a.v a.f e = g e := by
  obtain ⟨x,hx⟩ := b
  exact ⟨atlas x,hx⟩

theorem of_table {d : Table} {u : Args} {L : Chart} {k : List (Start d.b)}
    {ls : List (Leaf R)} (h : d.Valid) (p : d.Safe u L) (w : d.ports k ls) :
    Realizes d.n (fun e => chirality L * emit (imageRow u L) e ls) :=
  ⟨fun i => ⟨d.mapV u L i,d.mapF u L i,d.physical h p i⟩,fun e => d.read_ports h p e w⟩

end Realizes

namespace Args
variable (u : Args)
def depth : ℝ := 4 * (1 + u.y.val + u.n.val + u.j.val + u.t.val)
def foot (a b o : H) : H :=
  (u.n.val - u.y.val) • a + (u.j.val - u.y.val) • b + (u.t.val - u.y.val) • o
lemma depth_pos : 0 < u.depth := by
  have y := u.y.pos; have n := u.n.pos; have j := u.j.pos; have t := u.t.pos
  unfold depth; positivity
def replaceM (m : Scale) : Args := {u with m}
end Args

namespace Axes
variable (p : Axes) (u : Args)
def pole := p.a+p.b+p.c+p.d+p.o
def front : Axes := ⟨p.a,u.m.val • p.b,p.a + u.m.val • p.pole,p.o⟩
def offset := u.foot p.a p.b p.o
def pivot := p.offset u + u.depth • p.total
def chi := u.depth⁻¹ • (p.d - p.offset u)
def coreCover (e : Test) := e.face p.a p.b p.c p.d +
  e.tri (u.z.val • p.c) (u.m.val • (u.k.val • p.b)) p.o -
  e.tri (u.z.val • p.c) (u.k.val • p.d) p.o + e.tri p.a (u.k.val • p.d) p.o
def rim (e : Test) := e.disk u p.a p.b p.c p.d p.o
def middle (e : Test) :=
  let m := fun v : H => (12:ℝ) • v + p.total
  e.disk u (m p.a) (m p.b) (m (p.b - p.a + p.pivot u)) (m (p.pivot u)) (m p.o)
def chain (N : H) (e : Test) :=
  let r := fun x : H => (24:ℝ) • x + (p.total + N)
  e.strips u.k.val p.a p.b p.o (r p.a) (r p.b) (r p.o)

lemma frontC : (p.front u).c = u.m.val • (p.b+p.pole) := by
  rw [front,c]
  dsimp only
  rw [smul_add]; abel

lemma frontDet : (p.front u).det = (u.m.val * u.m.val * 2) * p.det := by
  simp only [det,front,pole,c,vol,four,asRow,det3,Pi.smul_apply,Pi.add_apply,
      Pi.sub_apply,smul_eq_mul]
  ring
lemma frontTurn : (p.front u).turn = p.turn := by
  rw [turn,frontDet,sgn_mul,sgn_pos (mul_pos (mul_pos u.m.pos u.m.pos) (by norm_num)),one_mul]
  rfl
lemma frontSolid (h : p.Solid) : (p.front u).Solid := by
  have hp : 0 < p.pole 3 := add_pos (add_pos (add_pos (add_pos h.a h.b) h.c) h.d) h.o
  refine ⟨?_,h.a,mul_pos u.m.pos h.b,?_,add_pos h.a (mul_pos u.m.pos hp),h.o⟩
  · rw [frontDet]
    exact mul_ne_zero (mul_pos (mul_pos u.m.pos u.m.pos) (by norm_num : (0:ℝ) < 2)).ne' h.nz
  · rw [frontC]; exact mul_pos u.m.pos (add_pos h.b hp)
end Axes
end
end HexMesh.Cone
