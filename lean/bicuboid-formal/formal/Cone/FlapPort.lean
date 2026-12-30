import Cone.FlapCover
namespace HexMesh.Cone.Shell
open Sweep Sweep.Equator Sweep.Params Collar Proj Filter Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Sheet
variable (p r : Sheet)

def front (e : ℝ) := Flap.g20 (p.params r).m r.grid e

lemma third (L : H) (e : ℝ) (z : Test) :
    p.debit L e skip3 z = tube z (beamrail L e (p.ra.val • hom p.A))
     (beamrail L e (p.wd.val • hom p.D)) (beamrail L e (hom p.O)) := by
  simp only [debit,Frame4.holes,skip3,Bool.false_eq_true,if_true,if_false,zero_sub,neg_zero,zero_add]
  change tube z (Scale.unit.val • beamrail L e p.axes.a) (p.l.val • beamrail L e p.axes.d)
    (beamrail L e (hom p.O)) = _
  rw [show Scale.unit.val=(1:ℝ) from rfl,one_smul,beamrail_scale,p.left]
  rfl

lemma tint (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c)) :
    p.dye = Layout.tint2 (p.params r) := by
  have q : p.y.val = (Scale.unit.ratio (p.params r).m).val := by
    change p.rc.val / (p.ra.val*p.c) = 1/(p.b/r.b)
    rw [hr]
    have a := p.hb
    have b := p.hc
    have c := r.hb
    have d := p.rc.pos
    field_simp
  have z := (show ∀ x y : Scale, x.val=y.val → x=y from by rintro ⟨x,_⟩ ⟨y,_⟩ h;cases h;rfl) _ _ q
  unfold dye
  rw [z]
  rfl

theorem port (np : orient p.A p.B p.D p.O ≠ 0) (nr : orient r.A r.B r.D r.O ≠ 0)
    (ha : p.A = r.A) (hb : p.B = r.B) (ho : p.O = r.O)
    (a : p.ra = r.ra) (b : p.wb = r.wb)
    (hr : p.ra.val = p.rc.val * (p.b/r.b/p.c))
    (hw : r.wd.val = p.wb.val * (r.d/p.b))
    (s : sgn (orient r.A r.B r.D r.O) = -sgn (orient p.A p.B p.D p.O))
    {L : H} {e : ℝ} (he : 0 < e) (rt : Route p.grid (p.front r e) L skip3) :
    ∀ᶠ t in tiny, Realizes 163 (fun z => sgn (orient p.A p.B p.D p.O) * p.boundary z +
      sgn (orient r.A r.B r.D r.O) * r.boundary z - sgn (orient p.A p.B p.D p.O) * p.debit L t skip3 z) := by
  have h1 : p.axes.a = r.axes.a := by simp only [axes,a,ha]
  have h2 : p.axes.o = r.axes.o := congrArg hom ho
  have h3 : sgn r.grid.det = -sgn (orient p.A p.B p.D p.O) := r.spin.trans s
  have spin : sgn (p.front r e).det = -sgn (orient p.A p.B p.D p.O) := by
    rw [front,Flap.det20,sgn_mul,sgn_pos (pow_pos (p.params r).m.pos 2),one_mul,h3]
  have solid : (Flap.base r.grid).Solid := r.solid nr
  have sides := Flap.cover r.grid e (p.params r) solid he
  have d := rt.travel p.dye (sgn_ne np) p.spin spin h1 (p.common r a hb) h2 p.gridP
    (Flap.frames_pos (p.params r).m r.grid e solid he).2.2.2.2
  filter_upwards [d] with t g
  apply (sides.add g).pointwise
  intro z
  rw [h3,show Flap.base r.grid=r.axes from rfl,p.second r z a b hb hw,s]
  unfold score
  rw [p.disk_grid]
  change _ * (_ - (p.front r e).disk (Layout.tint2 (p.params r)) z) + _ = _
  rw [←p.tint r hr]
  unfold debit
  ring
end Sheet
end
end HexMesh.Cone.Shell
#print axioms HexMesh.Cone.Shell.Sheet.port
