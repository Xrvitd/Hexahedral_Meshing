import S488.Hub

/-! The tilted cell on the first sheet of a pair. Its new corner above `a`
lies in the three hub disks `s₁`, `s₂`, `s₃`. Tilts are 1, m, m, 1. -/
namespace HexMesh.Cone.Sweep.Star
noncomputable section
open Collar Proj Filter Topology Equator Trident Frame4
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
variable (m : Scale) (f : Frame4) (X Y : ℝ)

def tP := X • f.a + Y • f.b + f.d + f.o
def tA := f.a + tP f X Y
def tB := f.b + m.val • tP f X Y
def tC := f.c + m.val • tP f X Y
def tD := f.d + tP f X Y

def s₁ : Frame4 := ⟨f.a,(1/m.val) • f.b,tA f X Y,f.o⟩
def s₂ : Frame4 := ⟨tD f X Y,f.d,tA f X Y,f.o⟩
def u₂ : Frame4 := ⟨tD f X Y,f.d,(1/m.val) • tC m f X Y,f.o⟩
def s₃ : Frame4 := ⟨tB m f X Y,tC m f X Y,tA f X Y,f.o⟩
def u₃ : Frame4 := ⟨tB m f X Y,tC m f X Y,f.b,f.o⟩

lemma undo (x : H) : (1/m.val) • (m.val • x) = x := by
  rw [smul_smul,one_div,inv_mul_cancel₀ m.pos.ne',one_smul]

lemma cs₁ : (s₁ m f X Y).c = (1/m.val) • tB m f X Y := by
  change (1/m.val) • f.b + (f.a+tP f X Y) - f.a = (1/m.val) • (f.b+m.val • tP f X Y)
  rw [smul_add,undo]
  abel
lemma cs₂ : (s₂ f X Y).c = f.a := by
  change f.d+(f.a+tP f X Y)-(f.d+tP f X Y) = f.a
  abel
lemma cu₂ : (u₂ m f X Y).c = (1/m.val) • f.c := by
  change f.d+(1/m.val) • (f.c+m.val • tP f X Y)-(f.d+tP f X Y) = (1/m.val) • f.c
  rw [smul_add,undo]
  abel
lemma cs₃ : (s₃ m f X Y).c = tD f X Y := by
  change (f.b+f.d-f.a+m.val • tP f X Y)+(f.a+tP f X Y)-(f.b+m.val • tP f X Y) = f.d+tP f X Y
  abel
lemma cu₃ : (u₃ m f X Y).c = f.c := by
  change (f.c+m.val • tP f X Y)+f.b-(f.b+m.val • tP f X Y) = f.c
  abel

lemma mP : f.mix ⟨X,Y,1,1⟩ = tP f X Y := by
  funext i;simp only [tP,Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mA : f.mix ⟨1+X,Y,1,1⟩ = tA f X Y := by
  funext i;simp only [tA,tP,Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mB : f.mix ⟨m.val*X,1+m.val*Y,m.val,m.val⟩ = tB m f X Y := by
  funext i;simp only [tB,tP,Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mC : f.mix ⟨m.val*X-1,1+m.val*Y,1+m.val,m.val⟩ = tC m f X Y := by
  funext i
  simp only [tC,tP,Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mD : f.mix ⟨X,Y,2,1⟩ = tD f X Y := by
  funext i;simp only [tD,tP,Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mb : f.mix ⟨0,1/m.val,0,0⟩ = (1/m.val) • f.b := by
  funext i;simp only [Frame4.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma mC' : f.mix ⟨X-1/m.val,1/m.val+Y,1/m.val+1,1⟩ = (1/m.val) • tC m f X Y := by
  have h := m.pos
  funext i
  simp only [tC,tP,Frame4.mix,Frame4.c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma det_s₁ : (s₁ m f X Y).det = (1/m.val)*f.det := by
  have h := f.coord_volume A ⟨0,1/m.val,0,0⟩ ⟨1+X,Y,1,1⟩ O
  rw [atA,mb,mA,atO] at h
  unfold Frame4.det s₁
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det_s₂ : (s₂ f X Y).det = Y*f.det := by
  have h := f.coord_volume ⟨X,Y,2,1⟩ D₀ ⟨1+X,Y,1,1⟩ O
  rw [mD,atD,mA,atO] at h
  unfold Frame4.det s₂
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det_u₂ : (u₂ m f X Y).det = (-((X+Y)/m.val))*f.det := by
  have h := f.coord_volume ⟨X,Y,2,1⟩ D₀ ⟨X-1/m.val,1/m.val+Y,1/m.val+1,1⟩ O
  rw [mD,atD,mC',atO] at h
  unfold Frame4.det u₂
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det_s₃ : (s₃ m f X Y).det = (X+2+m.val*Y)*f.det := by
  have h := f.coord_volume ⟨m.val*X,1+m.val*Y,m.val,m.val⟩ ⟨m.val*X-1,1+m.val*Y,1+m.val,m.val⟩ ⟨1+X,Y,1,1⟩ O
  rw [mB,mC,mA,atO] at h
  unfold Frame4.det s₃
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma det_u₃ : (u₃ m f X Y).det = (-(m.val*(X+1)))*f.det := by
  have h := f.coord_volume ⟨m.val*X,1+m.val*Y,m.val,m.val⟩ ⟨m.val*X-1,1+m.val*Y,1+m.val,m.val⟩ B O
  rw [mB,mC,atB,atO] at h
  unfold Frame4.det u₃
  dsimp only
  rw [h,show vol f.a f.b f.d f.o = f.det from rfl]
  norm_num only [vol,four,asRow,det3,A,B,C,D₀,O,Rate.v₀,Rate.v₁,Rate.v₂,Rate.v₃]
  all_goals ring

lemma tP_pos (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) : 0 < tP f X Y 3 := by
  have a : 0 < f.a 3 := h.a
  have b : 0 < f.b 3 := h.b
  have d : 0 < f.d 3 := h.d
  have o : 0 < f.o 3 := h.o
  simp only [tP,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  positivity

lemma tips_pos (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) :
    0 < tA f X Y 3 ∧ 0 < tB m f X Y 3 ∧ 0 < tC m f X Y 3 ∧ 0 < tD f X Y 3 := by
  have r := tP_pos f X Y h hx hy
  have mr := mul_pos m.pos r
  exact ⟨add_pos h.a r,add_pos h.b mr,add_pos h.c mr,add_pos h.d r⟩

lemma frames (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) :
    (s₁ m f X Y).Pos ∧ (s₂ f X Y).Pos ∧ (u₂ m f X Y).Pos ∧ (s₃ m f X Y).Pos ∧
      (u₃ m f X Y).Pos := by
  obtain ⟨x,y,z,w⟩ := tips_pos m f X Y h hx hy
  have i := one_div_pos.mpr m.pos
  simp only [Frame4.Pos,cs₁,cs₂,cu₂,cs₃,cu₃]
  exact ⟨⟨h.a,mul_pos i h.b,mul_pos i y,x,h.o⟩,⟨w,h.d,h.a,x,h.o⟩,
    ⟨w,h.d,mul_pos i h.c,mul_pos i z,h.o⟩,⟨y,z,w,x,h.o⟩,⟨y,z,h.c,h.b,h.o⟩⟩

def lid (z : Test) := slab z (f.a,tA f X Y) (f.b,tB m f X Y) (f.c,tC m f X Y) (f.d,tD f X Y)

lemma rise (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) :
    Runs (tP f X Y) (f.a,tA f X Y) ∧ Runs (tP f X Y) (f.b,tB m f X Y) ∧
    Runs (tP f X Y) (f.c,tC m f X Y) ∧ Runs (tP f X Y) (f.d,tD f X Y) := by
  obtain ⟨x,y,z,w⟩ := tips_pos m f X Y h hx hy
  exact ⟨⟨h.a,x,_,zero_lt_one,by simp [tA]⟩,⟨h.b,y,_,m.pos,rfl⟩,⟨h.c,z,_,m.pos,rfl⟩,
    ⟨h.d,w,_,zero_lt_one,by simp [tD]⟩⟩

lemma ceiling : Diag (tA f X Y) (tB m f X Y) (tC m f X Y) (tD f X Y) :=
  Diag.unit (by unfold tA tB tC tD Frame4.c;abel)

lemma lid_solid (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) :
    Realizes 1 (fun z => sgn f.det * lid m f X Y z) := by
  obtain ⟨a,b,c,d⟩ := rise m f X Y h hx hy
  have s := (f.surfaces ⟨X,Y,1,1⟩).1
  rw [mP] at s
  exact one a b c d f.quadrilateral (ceiling m f X Y) (sgn_ne h.nz)
    (congrArg sgn (s.trans (one_mul _)))

lemma turned {a b c d a' b' c' d' : Space} (da : D d a a' d') (cd : D c d d' c')
    (top : D a' b' c' d') (bc : D b c c' b') (z : Test) :
    z.quad d' d a a' = z.quad d a a' d' ∧ z.quad d' d c c' = -z.quad c d d' c' ∧
    z.quad b' c' d' a' = z.quad a' b' c' d' ∧ z.quad b' c' c b = -z.quad b c c' b' :=
  ⟨(da.rot.rot.rot.rotQ z).symm,(cd.flip.rot.rotQ z).trans ((cd.flip.rotQ z).trans (cd.flipQ z)),
    top.rotQ z,(bc.flip.rotQ z).trans (bc.flipQ z)⟩

lemma sides (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (z : Test) :
    z.face f.a f.b f.c f.d = lid m f X Y z +
      z.face f.a ((1/m.val) • f.b) ((1/m.val) • tB m f X Y) (tA f X Y) +
      (z.face (tD f X Y) f.d f.a (tA f X Y) -
        z.face (tD f X Y) f.d ((1/m.val) • f.c) ((1/m.val) • tC m f X Y)) +
      (z.face (tB m f X Y) (tC m f X Y) (tD f X Y) (tA f X Y) -
        z.face (tB m f X Y) (tC m f X Y) f.c f.b) := by
  obtain ⟨a,b,c,d⟩ := rise m f X Y h hx hy
  obtain ⟨x,y,w,v⟩ := tips_pos m f X Y h hx hy
  have i := one_div_pos.mpr m.pos
  obtain ⟨q₁,q₂,q₃,q₄⟩ := turned (d.side a) (c.side d) ((ceiling m f X Y).dropped x y w v) (b.side c) z
  dsimp only at q₁ q₂ q₃ q₄
  simp only [lid,slab,side,Test.face,drop_scale _ i]
  rw [q₁,q₂,q₃,q₄]
  ring

open Layout (tint1 tint2)
def tintC (u : Args) : Dye := ⟨u.z.ratio u.m,u.k.ratio u.m,Scale.unit.ratio u.m,u.k⟩

/-- the first sheet is the cell, its hub disk at `s₁`, and two pairs of disks -/
lemma peel (u : Args) (h : (base f).Solid) (hx : 0 < X) (hy : 0 < Y) (hm : u.m=m) (z : Test) :
    f.disk (tint2 u) z = lid m f X Y z + (s₁ m f X Y).disk (tintA u) z +
      ((s₂ f X Y).disk (tint1 u) z - (u₂ m f X Y).disk (tint1 u) z) +
      ((s₃ m f X Y).disk (tintC u) z - (u₃ m f X Y).disk (tintC u) z) := by
  have m0 := m.pos
  simp only [Frame4.disk,tint1,tint2,tintA,tintC,cs₁,cs₂,cu₂,cs₃,cu₃,Scale.unit,Scale.prod,
    Scale.ratio,one_smul,hm]
  have e₁ (x : H) : (m.val*u.k.val) • ((1/m.val) • x) = u.k.val • x := by
    rw [smul_smul,show m.val*u.k.val*(1/m.val)=u.k.val by field_simp]
  have e₂ (x : H) : u.z.val • ((1/m.val) • x) = (u.z.val/m.val) • x := by
    rw [smul_smul,mul_one_div]
  have e₃ (x : H) : u.k.val • ((1/m.val) • x) = (u.k.val/m.val) • x := by
    rw [smul_smul,mul_one_div]
  simp only [s₁,s₂,s₃,u₂,u₃,e₁,e₂,e₃]
  rw [sides m f X Y h hx hy z]
  ring

end
end HexMesh.Cone.Sweep.Star
