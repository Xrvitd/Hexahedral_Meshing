import Cone.Span
/-! Six positive diagonal relations and one nonzero corner suffice. -/
namespace HexMesh.Cone.Collar
noncomputable section
open Proj
set_option maxHeartbeats 1200000

private lemma inner {a b c d e f g h : Space}
    (q : Diag (hom a) (hom b) (hom c) (hom d))
    (j : Diag (hom a) (hom b) (hom f) (hom e))
    (k : Diag (hom b) (hom c) (hom g) (hom f))
    (l : Diag (hom a) (hom d) (hom h) (hom e))
    (nz : orient a b d e ≠ 0) :
    ∃ p : Form, val p a = 0 ∧ val p b = 0 ∧ val p c = 0 ∧ val p d = 0 ∧
      0 < val p e ∧ 0 < val p f ∧ 0 < val p g ∧ 0 < val p h := by
  let t := orient a b d e
  let L := t • plane (hom a) (hom b) (hom d)
  obtain ⟨p,hp⟩ := restriction L
  have ha : L (hom a) = 0 := by simp [L]
  have hb : L (hom b) = 0 := by simp [L]
  have hd : L (hom d) = 0 := by simp [L]
  have hc : L (hom c) = 0 := by change t * vol _ _ _ _ = 0; rw [q.flat,mul_zero]
  have he : 0 < L (hom e) := mul_self_pos.mpr nz
  have hf := j.pos L ha hb he
  refine ⟨p,?_⟩
  simp only [hp]
  exact ⟨ha,hb,hc,hd,he,hf,k.pos L hb hc hf,l.pos L ha hd he⟩

def box (a b c d e f g h : Space) : Corner → Space
  | (false,false,false) => a
  | (true,false,false) => b
  | (true,true,false) => c
  | (false,true,false) => d
  | (false,false,true) => e
  | (true,false,true) => f
  | (true,true,true) => g
  | (false,true,true) => h

def D (a b c d : Space) := Diag (hom a) (hom b) (hom c) (hom d)
def J (a b c d : Space) := sgn (orient a b c d)

variable {a b c d e f g h : Space}

lemma jump (q : D a b c d) (t : D a b f e) : J b a c f = -J a b d e := Diag.travel q t
lemma cir (a b c d : Space) : J a b c d = J a c d b := congrArg sgn (cycle _ _ _ _)
lemma invJ (a b c d : Space) : J a b c d = -J a b d c := by
  unfold J orient; rw [swap₃,sgn_minus]
lemma invK (a b c d : Space) : J a b c d = -J a c b d := by
  unfold J orient; rw [swap₂,sgn_minus]
lemma nzJ (p : J a b c d ≠ 0) : orient a b c d ≠ 0 := by
  intro he; exact p (by rw [J,he,sgn_zero])

lemma ring_frame (q : D a b c d) (r : D e f g h) (s : D a b f e)
    (t : D b c g f) (u : D c d h g) (w : D d a e h) (nz : J a b d e ≠ 0) :
    ∃ p : Walls, Frame p (box a b c d e f g h) ∧ ∀ i, sgn (jac p i) = J a b d e := by
  unfold D at *
  have jb := jump q s
  have jd : J d c a h = -J a b d e := by
    rw [invK, jump q.flip w.rot.flip,invK a d b e]; ring
  have jc : J c d b g = J a b d e := by
    rw [invK, jump q.rot t,invK b c a f,jb]; ring
  have je : J e f h a = -J a b d e := by
    rw [cir e f h a,cir e h a f,jump s.flip w.rot, cir a e b d]
  have jf : J f e g b = J a b d e := by
    rw [jump r s.flip.rot,je,_root_.neg_neg]
  have jh : J h g e d = J a b d e := by
    rw [invK,jump r.flip w.rot.rot,invK e h f a,je]; ring
  have jg : J g h f c = -J a b d e := by
    rw [invK,jump r.rot t.flip.rot,invK f g e b,jf]; ring
  obtain ⟨p0,a0,b0,c0,d0,e0,f0,g0,h0⟩ := inner q s t w.rot.flip (nzJ nz)
  obtain ⟨p1,e1,f1,g1,h1,a1,b1,c1,d1⟩ := inner r s.flip.rot t.flip.rot w.rot.rot (nzJ (by rw [je]; exact neg_ne_zero.mpr nz))
  obtain ⟨p2,a2,b2,f2,e2,d2,c2,g2,h2⟩ := inner s q t.flip w.rot (nzJ (by rw [invJ]; exact neg_ne_zero.mpr nz))
  obtain ⟨p3,b3,c3,g3,f3,a3,d3,h3,e3⟩ := inner t q.rot u.flip s.rot
    (nzJ (by rw [cir b c f a,cir b f a c,jb]; exact neg_ne_zero.mpr nz))
  obtain ⟨p4,c4,d4,h4,g4,b4,a4,e4,f4⟩ := inner u q.rot.rot w.flip t.rot
    (nzJ (by rw [invJ,show J c d b g = _ from jc]; exact neg_ne_zero.mpr nz))
  obtain ⟨p5,d5,a5,e5,h5,c5,b5,f5,g5⟩ := inner w q.rot.rot.rot s.flip u.rot
    (nzJ (by rw [cir d a h c,cir d h c a,jd]; exact neg_ne_zero.mpr nz))
  let p : Walls := ![fun b => if b then negRow p3 else p5,
    fun b => if b then negRow p4 else p2,fun b => if b then negRow p1 else p0]
  have sup : Supports p (box a b c d e f g h) := by
    rintro ⟨_|_,_|_,_|_⟩ ⟨i,_|_⟩ <;> fin_cases i <;>
      simp [OnSide,inward,testBit,p,box] <;> assumption
  have sg (i : Corner) : sgn (jac p i) = J a b d e := by
    have eq := sup.signCorner i
    rcases i with ⟨_|_,_|_,_|_⟩
    all_goals
      simp only [box,changeBit,parity,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        Bool.xor_true,Bool.xor_false,↓reduceIte,neg_one_mul,one_mul] at eq
      first | exact eq.symm | exact eq.symm.trans jc | exact eq.symm.trans jf | exact eq.symm.trans jh
            | exact neg_injective (eq.symm.trans jb) | exact neg_injective (eq.symm.trans jd)
            | exact neg_injective (eq.symm.trans je) | exact neg_injective (eq.symm.trans jg)
  refine ⟨p,⟨⟨orient a b d e,fun i => ?_⟩,sup⟩,sg⟩
  have hh : sgn (orient a b d e * jac p i) = 1 := by
    rw [sgn_mul,sg,J,sgn_sq (nzJ nz)]
  by_contra! ht
  unfold sgn at hh
  rw [if_neg (not_lt.mpr ht)] at hh
  split at hh <;> norm_num at hh
end
end HexMesh.Cone.Collar
