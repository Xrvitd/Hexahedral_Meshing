import Cone.LedgeSide
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


/-- The three auxiliary planes are ZWI, KIW and XJR. -/
structure Guides (p : Positions) (n l m : FormH) : Prop where
  nz : n (hom (p 5))=0
  nw : n (hom (p 4))=0
  ni : n (hom (p 11))=0
  nj : n (hom (p 10))=0
  nk : n (hom (p 9))<0
  lj : 0 < l (hom (p 10))
  lk : l (hom (p 9))=0
  li : l (hom (p 11))=0
  lw : l (hom (p 4))=0
  mi : m (hom (p 11))<0
  mx : m (hom (p 7))=0
  mj : m (hom (p 10))=0
  mr : m (hom (p 8))=0
  ny : 0 < n (hom (p 6))
  my : 0 < m (hom (p 6))
  nb : 0 < n (hom (p 2))
  mb : ¬Flat p 0 → 0 < m (hom (p 2))

lemma guides (v : Vista p o Ω) (low : Same p 6 7) :
    ∃ n l m, Guides p n l m := by
  obtain ⟨n,nz,nw,ni,nk,nc⟩ := ledge v
  obtain ⟨l,lj,lk,li,lw⟩ := side_two v
  obtain ⟨q,qi,qx,qj,qr⟩ := side_point (corner_basis v)
  let m := -q
  have mi : m (hom (p 11))<0 := neg_neg_of_pos qi
  have mx : m (hom (p 7))=0 := neg_eq_zero.mpr qx
  have mj : m (hom (p 10))=0 := neg_eq_zero.mpr qj
  have mr : m (hom (p 8))=0 := neg_eq_zero.mpr qr
  have nj := ledge_j v low nz nw ni
  have ny : 0 < n (hom (p 6)) := other_side (v.pic.tile 5).diag nz nj nk
  exact ⟨n,l,m,nz,nw,ni,nj,nk,lj,lk,li,lw,mi,mx,mj,mr,ny,
    other_side (v.pic.tile 8).diag.rot.rot mj mx mi,v.pic.upper.yz.lit nc.le nz ny,
    fun u => positive_b v u mi mx mj mr⟩

lemma flat_move (a : Vista p o Ω) (flat : Flat p 1) (x : Space) : OpenRay p x := by
  obtain ⟨i,j,b,h,hi,hj,hb,hh,eq⟩ := flat_ray a flat
  obtain ⟨m,s⟩ := (upper_wall a.pic 1).2
  have e : m (hom (p 10))=0 := (flat_iff a.pic 1 s).mp flat
  have a0 : m (hom (p 6))=0 := s.d0
  have b0 : m (hom (p 5))=0 := s.c0
  have d0 : m (hom (p 2))=0 := s.a0
  have z := congrArg m eq
  simp only [map_add,map_smul,smul_eq_mul,e,a0,b0,d0,mul_zero,zero_add] at z
  have hz := (mul_eq_zero.mp z.symm).resolve_right s.pos.ne'
  exact ⟨i,j,b,h,hi,hj,hb,hh,by simpa [hz] using eq⟩

end
end HexMesh.Cone.Collar.Window
