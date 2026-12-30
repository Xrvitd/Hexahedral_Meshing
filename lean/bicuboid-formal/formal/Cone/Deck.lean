import Cone.PlaneSide
namespace HexMesh.Cone.Collar
noncomputable section
open Set Shell
set_option maxHeartbeats 1200000

structure Deck (a b c d x y z w : Space) : Prop where
  roof : D a b c d
  xy : D a b y x
  yz : D b c z y
  zw : D c d w z
  wx : D d a x w

structure Skin (Ω : Set Space) (o a b c d x y z w : Space) : Prop extends Deck a b c d x y z w where
  cap : ∃ l, Support Ω o a b c d l
  side : ∃ l, Support Ω o b c z y l
  other : ∃ l, Support Ω o d a x w l

variable {a b c d e f g h o x y z w : Space} {Ω : Set Space}
lemma D.zero (q : D a b c d) {l : FormH} (ha : l (hom a) = 0)
    (hb : l (hom b) = 0) (hd : l (hom d) = 0) : l (hom c) = 0 := by
  obtain ⟨α,β,γ,δ,_,_,C,_,eq⟩ := q
  have t := congrArg l eq
  simp only [map_add,map_smul,smul_eq_mul,ha,hb,hd,mul_zero,zero_add] at t
  exact (mul_eq_zero.mp t).resolve_left C.ne'

lemma D.lit (q : D a b c d) {l : FormH} (hb : 0 ≤ l (hom b))
    (hc : l (hom c) = 0) (hd : 0 < l (hom d)) : 0 < l (hom a) := by
  obtain ⟨α,β,γ,δ,A,B,_,D',eq⟩ := q
  have t := congrArg l eq
  simp only [map_add,map_smul,smul_eq_mul,hc,mul_zero,add_zero] at t
  exact pos_of_mul_pos_right (t.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg B.le hb) (mul_pos D' hd)) A.le

lemma Deck.spread (d₀ : Deck a b c d x y z w) {l : FormH} (ha : l (hom a)=0)
    (hb : l (hom b)=0) (hc : l (hom c)=0) (hd : l (hom d)=0) (hx : l (hom x)=0) :
    l (hom y)=0 ∧ l (hom z)=0 ∧ l (hom w)=0 := by
  have hy := d₀.xy.zero ha hb hx
  have hz := d₀.yz.zero hb hc hy
  exact ⟨hy,hz,d₀.zw.zero hc hd hz⟩

lemma Deck.turn2 (p : Deck a b c d x y z w) : Deck c d a b z w x y :=
  ⟨p.roof.rot.rot,p.zw,p.wx,p.xy,p.yz⟩
lemma Skin.turn2 (p : Skin Ω o a b c d x y z w) : Skin Ω o c d a b z w x y := by
  obtain ⟨l,k⟩ := p.cap
  exact ⟨p.toDeck.turn2,⟨l,k.pos,k.c0,k.d0,k.a0,k.b0,k.nonneg⟩,p.other,p.side⟩

def Upper (p : Positions) (o : Space) (Ω : Set Space) :=
  Skin Ω o (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4)
def Lower (p : Positions) (o : Space) (Ω : Set Space) :=
  Skin Ω o (p 9) (p 8) (p 11) (p 10) (p 5) (p 4) (p 7) (p 6)

variable {p : Positions}
lemma panels (ad : Admissible p o) :
    Deck (p 3) (p 2) (p 1) (p 0) (p 7) (p 6) (p 5) (p 4) ∧
    Deck (p 9) (p 8) (p 11) (p 10) (p 5) (p 4) (p 7) (p 6) := by
  have m := ad.1
  exact ⟨⟨m 0,m 1,(m 4).rot.rot.rot.flip,(m 2).rot.rev,(m 3).rot⟩,
    ⟨m 6,m 7,(m 9).rot.rot.rot,(m 8).flip,(m 5).rot.rot.rot.flip⟩⟩

lemma skins (e₀ : Embedded p Ω) (k : IsCompact Ω) (cv : Convex ℝ Ω) (ho : o ∈ interior Ω)
    (ad : Admissible p o) : Upper p o Ω ∧ Lower p o Ω := by
  have atF (i : Face) : ∃ l, Support Ω o (p (face i).a) (p (face i).b)
      (p (face i).c) (p (face i).d) l := by
    apply supports k cv ho (e₀.side i) _ _ _ _ (ad.1 i) (ad.2.1 i)
    · exact convex_convexHull _ _
    all_goals rw [corners]; apply subset_convexHull; simp
  obtain ⟨l4,h4⟩ := atF 4
  obtain ⟨l3,h3⟩ := atF 3
  obtain ⟨l9,h9⟩ := atF 9
  obtain ⟨l5,h5⟩ := atF 5
  exact ⟨⟨(panels ad).1,atF 0,⟨l4,h4.pos,h4.d0,h4.c0,h4.b0,h4.a0,h4.nonneg⟩,
    ⟨l3,h3.pos,h3.b0,h3.c0,h3.d0,h3.a0,h3.nonneg⟩⟩,
    ⟨(panels ad).2,atF 6,⟨l9,h9.pos,h9.d0,h9.a0,h9.b0,h9.c0,h9.nonneg⟩,
     ⟨l5,h5.pos,h5.d0,h5.c0,h5.b0,h5.a0,h5.nonneg⟩⟩⟩

end
end HexMesh.Cone.Collar
