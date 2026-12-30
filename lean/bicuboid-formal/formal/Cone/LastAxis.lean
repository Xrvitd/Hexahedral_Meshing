import Cone.CornerAim
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


def Last (p : Positions) := Ahead (p 11) (p 7) (p 4) (p 8) (p 6) (p 10)
lemma last_lt {q : Face → Shape} (e : Last p) (h : Ordered p o q) :
    (q 9).b < (q 8).b := by
  obtain ⟨r,s,t,v,w,z,a,l,u⟩ := e
  rw [← (checked h 9 r).mp ⟨s,t,l⟩,← (checked h 8 v).mp ⟨w,z,u⟩]
  exact a

lemma eq_last (f : Roof) (s : Steps f) (L : H) :
    ((f.c-f.k)*(1+f.b*s.v)) • f.G s L + ((1+f.k*s.v)*(1+f.c*s.v)) • f.MY s L =
    ((1+f.k*s.v)*(1+f.b*s.v)) • f.MZ s L + ((f.b-f.k)*(1+f.c*s.v)) • f.F s L := by
  rw [f.Feq s L,f.Geq s L,add_comm (_ • f.MZ s L)]
  exact (skid (L:=L) f.ib f.ic s.hv s.hv (mul_pos f.hb s.hv)
    (mul_pos f.hc s.hv) s.kv f.yz (by ring) (by ring)).2.symm

lemma eq_rear (f : Roof) (s : Steps f) (L : H) :
    (f.c*(1+f.d*s.u)) • f.G s L + (1+f.c*s.v) • f.MW s L =
    (1+f.d*s.u) • f.MZ s L + (f.d*(1+f.c*s.v)) • f.J s L := by
  rw [f.Geq s L,f.Jeq s L,add_comm (_ • f.MZ s L)]
  simpa only [one_mul] using (skid (L:=L) f.hc f.hd s.hv s.hu (mul_pos f.hc s.hv)
    (mul_pos f.hd s.hu) zero_lt_one f.zw rfl rfl).2

lemma last_axis (h : LowerPlan p o) (z : Room h.f h.s o h.l L) (neg : h.f.k < 0) :
    Last (turnBottom h L) := by
  obtain ⟨_,y,v,w⟩ := h.waist z
  have b0 : Rep (h.f.F h.s L) (turnBottom h L 8) := ⟨z.b,rfl⟩
  have c0 : Rep (h.f.G h.s L) (turnBottom h L 11) := ⟨z.c,rfl⟩
  have d0 : Rep (h.f.J h.s L) (turnBottom h L 10) := ⟨z.d,rfl⟩
  have b := add_pos zero_lt_one (mul_pos h.f.hb h.s.hv)
  have d := add_pos zero_lt_one (mul_pos h.f.hd h.s.hu)
  refine compare_coeff c0 v y b0 w d0 (mul_pos h.f.ic b) (mul_pos h.f.hc d) ?_
    (eq_last h.f h.s L) (eq_rear h.f h.s L)
  have l : (1+h.f.k*h.s.v)*h.f.c < h.f.c-h.f.k := by
    linarith only [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg h.s.hv) h.f.hc,neg]
  convert mul_lt_mul_of_pos_right l (mul_pos b d) using 1 <;> ring
end
end HexMesh.Cone.Collar.Window
