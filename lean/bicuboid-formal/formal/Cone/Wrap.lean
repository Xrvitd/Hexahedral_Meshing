import Cone.Box

namespace HexMesh.Cone.Collar
noncomputable section
set_option maxHeartbeats 1000000

def walls (a b c d e f g h : Space) (z : Test) :=
  z.quad a b c d - z.quad e f g h - z.quad a b f e - z.quad b c g f -
    z.quad c d h g - z.quad d a e h

variable {a b c d e f g h : Space}

lemma wrap (q : D a b c d) (r : D e f g h) (s : D a b f e)
    (t : D b c g f) (u : D c d h g) (w : D d a e h) (nz : J a b d e ≠ 0) :
    Realizes 1 (fun z => J a b d e * walls a b c d e f g h z) := by
  obtain ⟨p,hp,sg⟩ := ring_frame q r s t u w nz
  refine ⟨fun _ => ⟨_,p,hp⟩,fun z => ?_⟩
  have v : Supports p (box a b c d e f g h) := hp.walls
  have w0 := ordered_wall v z (false,false,false) (2,false) rfl false
  have w1 := ordered_wall v z (false,false,true) (2,true) rfl false
  have w2 := ordered_wall v z (false,false,false) (1,false) rfl true
  have w3 := ordered_wall v z (true,false,false) (0,true) rfl false
  have w4 := ordered_wall v z (true,true,false) (1,true) rfl true
  have w5 := ordered_wall v z (false,true,false) (0,false) rfl false
  simp only [sg] at w0 w1 w2 w3 w4 w5
  change _ = J a b d e * (1 * z.quad a b c d) at w0
  change _ = J a b d e * (-1 * z.quad e f g h) at w1
  change _ = J a b d e * (-1 * z.quad a b f e) at w2
  change _ = J a b d e * (-1 * z.quad b c g f) at w3
  change _ = J a b d e * (-1 * z.quad c d h g) at w4
  change _ = J a b d e * (-1 * z.quad d a e h) at w5
  simp only [Fin.sum_univ_one,Brick.fire,Fintype.sum_prod_type,Fin.sum_univ_three,
    Fintype.sum_bool,w0,w1,w2,w3,w4,w5,walls]
  ring

lemma D.rot (p : D a b c d) : D b c d a := Diag.rot p
lemma D.flip (p : D a b c d) : D a d c b := Diag.flip p
lemma D.rev (p : D a b c d) : D b a d c := p.rot.flip
lemma D.shift (p : D a b c d) (x : Space) : J b c a x = J a b d x := Diag.next p _
lemma D.rotQ (p : D a b c d) (z : Test) : z.quad b c d a = z.quad a b c d := by
  have h : ({b,c,d,a} : Set Space) = {a,b,c,d} := by ext i; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  rw [Test.quad,Test.quad,h]; exact congrArg (_ * ·) (p.shift z.eye)
lemma D.flipQ (_p : D a b c d) (z : Test) : z.quad a d c b = -z.quad a b c d := by
  have h : ({a,d,c,b} : Set Space) = {a,b,c,d} := by ext i; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  rw [Test.quad,Test.quad,h,swap₂,sgn_minus,mul_neg]
lemma D.revQ (p : D a b c d) (z : Test) : z.quad b a d c = -z.quad a b c d := by
  rw [p.rot.flipQ,p.rotQ]
end
end HexMesh.Cone.Collar
