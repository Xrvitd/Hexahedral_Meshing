import Cone.Rays
namespace HexMesh.Cone.Collar
open Shell Shell.Adaptive
noncomputable section
set_option maxHeartbeats 1600000

variable {a b c d e f g h x y z w : H} {s t r u : ℝ}
lemma Rise.across {o : H} (p : Rise a b c d e f g h o) (nz : sgn (vol a b d o) ≠ 0)
    (hu : 0 < u) (ab : Link a b e f s t) (bc : Link b c f g t r)
    (ad : Link a d e h s u) : Link d c h g u r := by
  have q := p.flip.rot.rot
  have nz' : sgn (vol c b d o) ≠ 0 := by
    rw [p.flip.low.rot.next,p.flip.low.next,swap₂,sgn_minus]
    exact neg_ne_zero.mpr nz
  exact q.loop nz' bc.flip ab.flip ad hu

def Ray (a x L : H) := ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i • x = j • a + L

theorem pivot_ring (nz : vol a b c d ≠ 0) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (hu : 0 < u) (ab : Link a b e f s t) (bc : Link b c f g t r)
    (cd : Link c d g h r u) (da : Link d a h e u s) :
    ∃ L, Ray a e L ∧ Ray b f L ∧ Ray c g L ∧ Ray d h L := by
  obtain ⟨i,j,hi,hj,e₁⟩ := ab
  obtain ⟨k,l,hk,hl,e₂⟩ := bc
  obtain ⟨m,n,hm,hn,e₃⟩ := cd
  obtain ⟨p,q,hp,hq,e₄⟩ := da
  have zero : (i-q) • a + (k-j) • b + (m-l) • c + (p-n) • d = 0 := by
    rw [sub_smul,sub_smul,sub_smul,sub_smul]
    calc
      _ = (i • a-j • b) + (k • b-l • c) + (m • c-n • d) + (p • d-q • a) := by abel
      _ = 0 := by rw [←e₁,←e₂,←e₃,←e₄];abel
  have Hk : k = j := by
    have z := congrArg (plane a c d) zero
    simp only [map_add,map_smul,smul_eq_mul,p₁,p₂,p₃,mul_zero,zero_add,add_zero,map_zero] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by
      change vol a c d b ≠ 0; rw [←cycle]; exact nz))
  have Hm : m = l := by
    have z := congrArg (plane a b d) zero
    simp only [map_add,map_smul,smul_eq_mul,p₁,p₂,p₃,mul_zero,zero_add,add_zero,map_zero] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by
      change vol a b d c ≠ 0; rw [swap₃]; exact neg_ne_zero.mpr nz))
  subst k; subst m
  have z₁ := sub_eq_sub_iff_sub_eq_sub.mp e₁
  have z₂ := sub_eq_sub_iff_sub_eq_sub.mp e₂
  have z₃ := sub_eq_sub_iff_sub_eq_sub.mp e₃
  refine ⟨s • e-i • a,⟨s,i,hs,hi,by abel⟩,⟨t,j,ht,hj,?_⟩,⟨r,l,hr,hl,?_⟩,⟨u,n,hu,hn,?_⟩⟩
  · rw [z₁];abel
  · rw [z₁,z₂];abel
  · rw [z₁,z₂,z₃];abel

variable {p t : Positions} {o : Space}

theorem Layer.rays (h : Layer p t o) (ad : Admissible p o) (warp : ¬Planar p) :
    ∃ L, Ray (hom (p 4)) (hom (t 4)) L ∧ Ray (hom (p 5)) (hom (t 5)) L ∧
      Ray (hom (p 6)) (hom (t 6)) L ∧ Ray (hom (p 7)) (hom (t 7)) L := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,bc,cd,da⟩ := (h 0).around (ad.2.1 0)
  obtain ⟨x,hx,ax⟩ := (h 1).da.rot.flip.extend_link ha
  obtain ⟨y,hy,by'⟩ := (h 1).bc.extend_link hb
  obtain ⟨z,hz,cz⟩ := (h 2).cd.extend_link hc
  obtain ⟨w,hw,dw⟩ := (h 2).ab.rot.flip.extend_link hd
  have xy := (h 1).across (ad.2.1 1) hx ab by' ax
  have wz := (h 2).loop (ad.2.1 2) dw.flip cd.flip cz hz
  have wx := (h 3).loop (ad.2.1 3) dw.flip da ax hx
  have yz := (h 4).rot.loop (by rw [(h 4).low.next]; exact ad.2.1 4) cz.flip bc.flip by' hy
  exact pivot_ring (a:=hom (p 4)) (b:=hom (p 5)) (c:=hom (p 6)) (d:=hom (p 7))
    warp hw hz hy hx wz.flip yz.flip xy.flip wx
end
end HexMesh.Cone.Collar
