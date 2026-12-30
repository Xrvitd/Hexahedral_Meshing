import Cone.NetLedger

/-! One bit per red/blue pair determines both incidences. The two
radial terms therefore cancel in the shell sum whether the seam
was removed or retained. -/
namespace HexMesh.Cone.Sweep.Net
noncomputable section
open Collar Shell Proj
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800


abbrev Cuts := ℕ → ℕ → Bool
def clips (u : Cuts) (a b c d : ℕ) : Cut :=
  ⟨u c b,u c d,u a d⟩

def count (u : Cuts) (a b c d y x : ℕ) : ℕ :=
  (clips u a b c d).cost+13+((clips u a b y x).cost+13)+6

namespace Marking
variable (m : Marking) (u : Cuts)
def tab (i j : ℕ) (z : Test) :=
  m.sides i j z - if u i j then m.gap i j z else 0
def page (a b c d : ℕ) (z : Test) :=
  z.quad (m.x a) (m.x b) (m.x c) (m.x d) -
    m.tab u a b z + m.tab u c b z - m.tab u c d z + m.tab u a d z
def connect (σ : ℤ) (a b c d y x : ℕ) : Prop :=
  m.Joined ⟨a,b,c,d⟩ ⟨a,b,y,x⟩ (clips u a b c d) (clips u a b y x) σ

lemma bound {a b c d y x : ℕ} {σ : ℤ} (nz : σ ≠ 0)
    (p : m.connect u σ a b c d y x) :
    Realizes (count u a b c d y x) (fun z => σ * (m.page u a b c d z - m.page u a b y x z)) := by
  apply (m.join nz p).pointwise
  intro z
  simp only [bill,page,tab,clips]
  ring

/-- Six diagonal tests and one signed corner determine an inserted cap. -/
structure Cap (σ : ℤ) (a b c d e f g h : ℕ) : Prop where
  low : D (m.x a) (m.x b) (m.x c) (m.x d)
  high : D (m.x e) (m.x f) (m.x g) (m.x h)
  ab : D (m.x a) (m.x b) (m.x f) (m.x e)
  bc : D (m.x b) (m.x c) (m.x g) (m.x f)
  cd : D (m.x c) (m.x d) (m.x h) (m.x g)
  da : D (m.x d) (m.x a) (m.x e) (m.x h)
  depth : J (m.x a) (m.x b) (m.x d) (m.x e) = σ

lemma credit {a b c d e f g h : ℕ} {σ : ℤ} (nz : σ ≠ 0)
    (p : m.Cap σ a b c d e f g h) :
    Realizes 1 (fun z => σ * (m.page u a b c d z - m.page u a b f e z -
      (m.page u c g f b z - m.page u c g h d z) -
      (m.page u h e f g z - m.page u h e a d z))) := by
  apply (wrap p.low p.high p.ab p.bc p.cd p.da (by rw [p.depth]; exact nz)).pointwise
  intro z
  have h1 := p.bc.rotQ z
  have h2 := p.cd.flipQ z
  have h3 : z.quad (m.x h) (m.x e) (m.x f) (m.x g) =
      z.quad (m.x e) (m.x f) (m.x g) (m.x h) := by
    rw [p.high.rot.rot.rotQ,p.high.rot.rotQ,p.high.rotQ]
  have h4 : z.quad (m.x h) (m.x e) (m.x a) (m.x d) =
      -z.quad (m.x d) (m.x a) (m.x e) (m.x h) := by
    rw [p.da.flip.rotQ,p.da.flipQ]
  simp only [p.depth,walls,page,h1,h2,h3,h4]
  ring

def Charge (σ : ℤ) (i : Face) (z : Test) :=
  (winding i * σ) * m.page u (face i).a.val (face i).b.val (face i).c.val (face i).d.val z

lemma closed {p : Positions} {o : Space} (ad : Admissible p o)
    (v : ∀ i : Shell.Id, m.x i.val = p i) (z : Test) :
    ∑ i : Face, m.Charge u (sense p o 0) i z = outside p o z := by
  unfold outside
  have ok : sense p o = fun i => winding i * sense p o 0 := funext ad.2.2
  conv_rhs => rw [ok]
  simp only [Charge,page,v,footprint]
  rw [ring_sum,ring_sum]
  simp only [face,winding]
  ring

end Marking

end
end HexMesh.Cone.Sweep.Net

#print axioms HexMesh.Cone.Sweep.Net.Marking.credit

