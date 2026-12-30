import Cone.PowerCheck

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj 
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)


def T := p.a • f.a + p.b • f.b + (-p.l) • f.d + p.d • f.o
def P := (1/e) • f.b + f.d + f.o
def E := f.a + p.m • P f e
def F := f.b + P f e
def G := f.c + P f e
def I := f.d + p.m • P f e
def U := (e/4) • f.a + p.v • f.b + (e*p.v+e^2*p.x) • f.d + f.o
def V := U p f e + F f e - f.a
def k := p.m - e*(p.m^2+p.m/4)
def j := e^2*p.m/((16*p.m+1)*p.l)
def W := V p f e + k p e • ((1/p.m) • f.d - f.b)
def Z := U p f e + j p e • (T p f - E p f e)

def g00 : Frame4 := ⟨f.c,G f e,f.b,f.o⟩
def g01 : Frame4 := ⟨f.c,G f e,(1/p.m) • f.d,f.o⟩
def g10 : Frame4 := ⟨I p f e,E p f e,f.d,f.o⟩
def g11 : Frame4 := ⟨I p f e,E p f e,G f e,f.o⟩
def g20 : Frame4 := ⟨f.a,p.m • f.b,E p f e,f.o⟩
def g21 : Frame4 := ⟨f.a,p.m • f.b,T p f,f.o⟩

lemma c00 : (g00 f e).c = F f e := by unfold Frame4.c g00 G F;dsimp;abel
lemma c01 : (g01 p f e).c = (1/p.m) • I p f e := by
  unfold Frame4.c g01 G I
  dsimp only
  rw [smul_add,smul_smul,one_div,inv_mul_cancel₀ p.mp.ne',one_smul]
  abel
lemma c10 : (g10 p f e).c = f.a := by unfold Frame4.c g10 I E;dsimp;abel
lemma c11 : (g11 p f e).c = F f e := by unfold Frame4.c g11 I E G F Frame4.c;dsimp;abel
lemma c20 : (g20 p f e).c = p.m • F f e := by
  unfold Frame4.c g20 E F
  dsimp only;rw [smul_add];abel

def outer : Axes := ⟨f.a,p.m • f.b,T p f,f.o⟩
def base : Axes := ⟨f.a,f.b,f.d,f.o⟩
lemma c21 : (g21 p f).c = (outer p f).c := rfl

lemma rho1 : V p f e - U p f e = (1:ℝ) • ((g11 p f e).d - (g10 p f e).d) := by
  simp only [V,F,g11,g10,G,Frame4.c,one_smul]
  abel
lemma rho0 : W p f e - V p f e = k p e • ((g01 p f e).d - (g00 f e).d) := by
  simp only [W,g00,g01,add_sub_cancel_left]
lemma rho2 : Z p f e - U p f e = j p e • ((g21 p f).d - (g20 p f e).d) := by
  simp only [Z,g21,g20,add_sub_cancel_left]

end Layout

end
end HexMesh.Cone.Sweep

