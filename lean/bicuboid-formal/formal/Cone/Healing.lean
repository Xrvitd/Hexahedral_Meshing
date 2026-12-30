import Cone.SweepBlocks

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)


open Params
variable (u : Args)

def tint0 : Dye := ⟨u.z,u.k,.unit,u.m.prod u.k⟩
def tint1 : Dye := ⟨Scale.unit.ratio u.m,u.s,.unit,u.k⟩
def tint2 : Dye := ⟨.unit,u.k,Scale.unit.ratio u.m,u.s⟩

lemma seamFG (z : Test) :
    (g00 f e).holes ((g00 f e).move (V p f e) (p.s00 e)) (tint0 u) skip1 z =
    - (g11 p f e).holes ((g11 p f e).move (V p f e) (p.s11 e)) (tint1 u) skip2 z := by
  have a : (p.s00 e).c = (p.s11 e).c := by unfold Rate.c s00 s11; dsimp; ring
  simp only [Frame4.holes,skip1,skip2,Bool.false_eq_true,if_true,if_false,sub_zero,
    zero_sub,add_zero,_root_.neg_neg,Frame4.move_c,c00,c11,a]
  rfl

lemma seamAE (z : Test) :
    (g10 p f e).holes ((g10 p f e).move (U p f e) (p.s10 e)) (tint1 u) skip1 z =
    (g20 p f e).holes ((g20 p f e).move (U p f e) (p.s20 e)) (tint2 u) skip3 z := by
  have a : (p.s10 e).c = (p.s20 e).a := by unfold Rate.c s10 s20; dsimp; ring
  simp only [Frame4.holes,skip1,skip3,Bool.false_eq_true,if_true,if_false,sub_zero,
    add_zero,zero_add,Frame4.move_c,c10,a]
  rfl

lemma heal (z : Test) :
    block0 p f e (tint0 u) z - block1 p f e (tint1 u) z + block2 p f e (tint2 u) z =
    ((g00 f e).disk (tint0 u) z - (g01 p f e).disk (tint0 u) z) -
    ((g10 p f e).disk (tint1 u) z - (g11 p f e).disk (tint1 u) z) +
    ((g20 p f e).disk (tint2 u) z - (g21 p f).disk (tint2 u) z) := by
  unfold block0 block1 block2 skip0
  rw [onestep,onestep]
  unfold score
  rw [seamFG,seamAE]
  ring

def cap (z : Test) := slab z (f.a,E p f e) (f.b,F f e) (f.c,G f e) (f.d,I p f e)
lemma rails (h : (base f).Solid) (he : 0 < e) :
    Runs (P f e) (f.a,E p f e) ∧ Runs (P f e) (f.b,F f e) ∧
    Runs (P f e) (f.c,G f e) ∧ Runs (P f e) (f.d,I p f e) := by
  obtain ⟨a,b,c,d⟩ := corners_pos p f e h he
  exact ⟨⟨h.a,a,_,p.mp,rfl⟩,⟨h.b,b,_,zero_lt_one,by simp [F]⟩,
    ⟨h.c,c,_,zero_lt_one,by simp [G]⟩,⟨h.d,d,_,p.mp,rfl⟩⟩

lemma roof : Diag (E p f e) (F f e) (G f e) (I p f e) :=
  Diag.unit (by unfold E F G I Frame4.c;abel)

lemma cap_solid (h : (base f).Solid) (he : 0 < e) :
    Realizes 1 (fun z => sgn f.det * cap p f e z) := by
  obtain ⟨a,b,c,d⟩ := rails p f e h he
  exact one a b c d f.quadrilateral (roof p f e) (sgn_ne h.nz) (congrArg sgn (center f e))

lemma walls (h : (base f).Solid) (he : 0 < e) (z : Test) :
    cap p f e z + z.face f.c (G f e) (F f e) f.b -
    z.face f.c (G f e) ((1/p.m) • I p f e) ((1/p.m) • f.d) -
    z.face (I p f e) (E p f e) f.a f.d +
    z.face (I p f e) (E p f e) (F f e) (G f e) +
    z.face f.a (p.m • f.b) (p.m • F f e) (E p f e) = z.face f.a f.b f.c f.d := by
  obtain ⟨a,b,c,d⟩ := rails p f e h he
  obtain ⟨hE,hF,hG,hI⟩ := corners_pos p f e h he
  have q : D (dropH (E p f e)) (dropH (F f e)) (dropH (G f e)) (dropH (I p f e)) := (roof p f e).dropped hE hF hG hI
  have r := (d.side a).flip
  simp only [cap,slab,side,Test.face,drop_scale _ p.mp,drop_scale _ (one_div_pos.mpr p.mp)]
  rw [(b.side c).rotQ z,(c.side d).flipQ z,r.rotQ z,(d.side a).flipQ z,
    q.rot.rot.rotQ z,q.rot.rotQ z,q.rotQ z]
  ring

end Layout

end
end HexMesh.Cone.Sweep

