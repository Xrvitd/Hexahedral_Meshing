import Cone.Margin00
import Cone.Margin01
import Cone.Margin10
import Cone.Margin11
import Cone.Margin20
import Cone.Margin21
import Cone.Poles
import Cone.LayoutPos

namespace HexMesh.Cone.Sweep
noncomputable section
open Collar Proj Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Layout
variable (p : Params) (f : Frame4) (e : ℝ)


open Params
def block0 (w : Dye) (z : Test) :=
    score (g00 f e) (V p f e) (p.s00 e) skip1 w z -
    score (g01 p f e) (W p f e) (p.s01 e) skip0 w z
def block1 (w : Dye) (z : Test) :=
    score (g10 p f e) (U p f e) (p.s10 e) skip1 w z -
    score (g11 p f e) (V p f e) (p.s11 e) skip2 w z
def block2 (w : Dye) (z : Test) :=
    score (g20 p f e) (U p f e) (p.s20 e) skip3 w z -
    score (g21 p f) (Z p f e) (p.s21 e) skip0 w z

lemma blocks (h : (base f).Solid) (t : (outer p f).Solid) (a b c : Dye) :
    ∀ᶠ e in tiny, Realizes 158 (fun z => sgn f.det *
      (block0 p f e a z - block1 p f e b z + block2 p f e c z)) := by
  filter_upwards [small_pos,large p f h,p.margin00,p.margin01,p.margin10,
    p.margin11,p.margin20,p.margin21] with e he l r00 r01 r10 r11 r20 r21
  obtain ⟨pk,pj,u,v,w,z⟩ := l
  obtain ⟨p00,p01,p10,p11,p20,p21⟩ := frames_pos p f e h t he
  have pm := p.mp
  have pl := p.hl
  have nz : sgn f.det ≠ 0 := sgn_ne h.nz
  have nn := neg_ne_zero.mpr nz
  have n2 := neg_ne_zero.mpr nn
  have d00 : sgn (g00 f e).det = sgn f.det := by
    rw [det00,one_mul]
  obtain ⟨l00,u00⟩ := poles00 p f e he
  obtain ⟨s00,m00,t00,j00⟩ := r00
  have ok00 := Frame4.certify nz d00 p00 v l00 u00 s00 m00 t00
  have d01 : sgn (g01 p f e).det = -sgn f.det := by
    rw [det01,sgn_mul,sgn_minus,sgn_pos (by positivity : 0 < 1 / (e*p.m)),neg_one_mul]
  obtain ⟨l01,u01⟩ := poles01 p f e he
  obtain ⟨s01,m01,t01⟩ := r01
  have ok01 := Frame4.certify nn d01 p01 w l01 u01 s01 m01 t01
  have d10 : sgn (g10 p f e).det = -sgn f.det := by
    rw [det10,sgn_mul,sgn_minus,sgn_pos (div_pos pm he),neg_one_mul]
  obtain ⟨l10,u10⟩ := poles10 p f e he
  obtain ⟨s10,m10,t10,j10⟩ := r10
  have ok10 := Frame4.certify nn d10 p10 u l10 u10 s10 m10 t10
  have d11 : sgn (g11 p f e).det = - -sgn f.det := by
    rw [det11,sgn_mul,sgn_pos (by positivity : 0 < 1/e+p.m+1),one_mul,_root_.neg_neg]
  obtain ⟨l11,u11⟩ := poles11 p f e he
  obtain ⟨s11,m11,t11⟩ := r11
  have ok11 := Frame4.certify n2 d11 p11 v l11 u11 s11 m11 t11
  have d20 : sgn (g20 p f e).det = sgn f.det := by
    rw [det20,sgn_mul,sgn_pos (pow_pos pm 2),one_mul]
  obtain ⟨l20,u20⟩ := poles20 p f e he
  obtain ⟨s20,m20,t20,j20⟩ := r20
  have ok20 := Frame4.certify nz d20 p20 u l20 u20 s20 m20 t20
  have d21 : sgn (g21 p f).det = -sgn f.det := by
    rw [det21,sgn_mul,sgn_minus,sgn_pos (mul_pos pl pm),neg_one_mul]
  obtain ⟨l21,u21⟩ := poles21 p f e he
  obtain ⟨s21,m21,t21⟩ := r21
  have ok21 := Frame4.certify nn d21 p21 z l21 u21 s21 m21 t21

  have a0 := run a nz ok00 ok01 rfl rfl rfl pk (rho0 p f e)
    (Frame4.safe_of d00 l00 u00 j00)
  have a1 := run b nn ok10 ok11 rfl rfl rfl zero_lt_one (rho1 p f e)
    (Frame4.safe_of d10 l10 u10 j10)
  have a2 := run c nz ok20 ok21 rfl rfl rfl pj (rho2 p f e)
    (Frame4.safe_of d20 l20 u20 j20)
  apply ((a0.add a1).add a2).pointwise
  intro z
  unfold block0 block1 block2
  ring

end Layout

end
end HexMesh.Cone.Sweep

