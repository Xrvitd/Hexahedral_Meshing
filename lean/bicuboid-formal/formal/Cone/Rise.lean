import Cone.Wrap

namespace HexMesh.Cone.Collar
noncomputable section
open Proj
set_option maxHeartbeats 1000000

structure Rise (a b c d e f g h o : H) : Prop where
  low : Diag a b c d
  high : Diag e f g h
  ab : Diag a b f e
  bc : Diag b c g f
  cd : Diag c d h g
  da : Diag d a e h
  depth : sgn (vol a b d e) = sgn (vol a b d o)
  turn : sgn (vol e f h o) = sgn (vol a b d o)

namespace Rise
variable {a b c d e f g h o : H}

lemma rot (p : Rise a b c d e f g h o) : Rise b c d a f g h e o := by
  refine ⟨p.low.rot,p.high.rot,p.bc,p.cd,p.da,p.ab,?_,?_⟩
  · rw [p.low.next,p.low.next,p.ab.last,p.depth]
  · rw [p.high.next,p.low.next,p.turn]

lemma flip (p : Rise a b c d e f g h o) : Rise a d c b e h g f o := by
  refine ⟨p.low.flip,p.high.flip,p.da.rot.flip,p.cd.rot.flip,p.bc.rot.flip,p.ab.rot.flip,?_,?_⟩
  · rw [swap₂,swap₂ a d b o,sgn_minus,sgn_minus,p.depth]
  · rw [swap₂,swap₂ a d b o,sgn_minus,sgn_minus,p.turn]

lemma scale (p : Rise a b c d e f g h o) {A B C D E F G H' K : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (he : 0 < E) (hf : 0 < F) (hg : 0 < G) (hh : 0 < H') (ho : 0 < K) :
    Rise (A • a) (B • b) (C • c) (D • d) (E • e) (F • f) (G • g) (H' • h) (K • o) := by
  refine ⟨p.low.rescale ha hb hc hd,p.high.rescale he hf hg hh,p.ab.rescale ha hb hf he,
    p.bc.rescale hb hc hg hf,p.cd.rescale hc hd hh hg,p.da.rescale hd ha he hh,?_,?_⟩
  · rw [vol_sgn _ _ _ _ ha hb hd he,vol_sgn _ _ _ _ ha hb hd ho,p.depth]
  · rw [vol_sgn _ _ _ _ he hf hh ho,vol_sgn _ _ _ _ ha hb hd ho,p.turn]

lemma norm (p : Rise a b c d e f g h o)
    (ha : 0 < a 3) (hb : 0 < b 3) (hc : 0 < c 3) (hd : 0 < d 3)
    (he : 0 < e 3) (hf : 0 < f 3) (hg : 0 < g 3) (hh : 0 < h 3) (ho : 0 < o 3) :
    Rise (hom (dropH a)) (hom (dropH b)) (hom (dropH c)) (hom (dropH d))
      (hom (dropH e)) (hom (dropH f)) (hom (dropH g)) (hom (dropH h)) (hom (dropH o)) := by
  rw [hom_drop ha,hom_drop hb,hom_drop hc,hom_drop hd,hom_drop he,hom_drop hf,
    hom_drop hg,hom_drop hh,hom_drop ho]
  exact p.scale (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hc) (inv_pos.mpr hd)
    (inv_pos.mpr he) (inv_pos.mpr hf) (inv_pos.mpr hg) (inv_pos.mpr hh) (inv_pos.mpr ho)

end Rise

/-- A homology with centre o. -/
def push (n : H →ₗ[ℝ] ℝ) (o : H) : H →ₗ[ℝ] H where
  toFun x := x + n x • o
  map_add' a b := by rw [map_add,add_smul]; abel
  map_smul' u a := by rw [map_smul,smul_add,smul_smul]; rfl
lemma pushing (n : H →ₗ[ℝ] ℝ) (o a : H) : push n o a = a + n a • o := rfl

lemma along {u v : ℝ} (a b o : H) (hu : 0 < u) (hv : 0 < v) :
    Diag a b (b + v • o) (a + u • o) := by
  refine ⟨v,u,u,v,hv,hu,hu,hv,?_⟩
  rw [smul_add,smul_add v,smul_comm u v o]; abel

lemma vpush (a b c o : H) (s t u : ℝ) :
    vol (a + s • o) (b + t • o) (c + u • o) o = vol a b c o := by
  have h (x y z : H) (k : ℝ) : vol x y (z + k • o) o = vol x y z o := by
    rw [swap₃,vadd,vmul,on₃,mul_zero,add_zero,swap₃ x y o,_root_.neg_neg]
  rw [h,swap₂,h,swap₂,swap₁ (a+s • o),swap₂ b,h,swap₂ b c a o,swap₁ b a]
  ring

lemma radial {a b c d o : H} (n : H →ₗ[ℝ] ℝ) (q : Diag a b c d)
    (ha : 0 < n a) (hb : 0 < n b) (hc : 0 < n c) (hd : 0 < n d) :
    Rise a b c d (push n o a) (push n o b) (push n o c) (push n o d) o := by
  refine ⟨q,q.map (push n o),along _ _ _ ha hb,along _ _ _ hb hc,along _ _ _ hc hd,
    along _ _ _ hd ha,?_,?_⟩
  · rw [pushing,vadd,on₁,zero_add,vmul,sgn_mul,sgn_pos ha,one_mul]
  · rw [pushing,pushing,pushing,vpush]

end
end HexMesh.Cone.Collar
