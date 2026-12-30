import Cone.Tune
namespace HexMesh.Cone.Collar
noncomputable section
open Set

/-- The large dilation is chosen once per shell, before normalization. -/
structure Room (f : Roof) (s : Steps f) (o : Space) (l : FormH) (L : H) : Prop where
  orig : Rep L o
  high : 1 < l L
  e : 0 < f.E s L 3
  b : 0 < f.F s L 3
  c : 0 < f.G s L 3
  d : 0 < f.J s L 3

lemma room (f : Roof) (s : Steps f) (o : Space) {l : FormH}
    (po : 0 < l (hom o)) (a : 0 < f.A 3) (b : 0 < f.B 3) (c : 0 < f.C 3) (d : 0 < f.D 3) :
    ∃ L, Room f s o l L := by
  let t := 1 + (l (hom o))⁻¹ + |f.P 3| + |f.Q 3|
  have ht : 0 < t := by unfold t; positivity
  let L := t • hom o
  have eq : L 3 = t := mul_one t
  have hp : 0 < (f.P+L) 3 := by
    rw [Pi.add_apply,eq]; unfold t; linarith [inv_pos.mpr po,neg_le_abs (f.P 3),abs_nonneg (f.Q 3)]
  have hq : 0 < (f.Q+L) 3 := by
    rw [Pi.add_apply,eq]; unfold t; linarith [inv_pos.mpr po,neg_le_abs (f.Q 3),abs_nonneg (f.P 3)]
  refine ⟨L,(Rep.unit o).copy ht,?_,add_pos a (mul_pos s.hu hp),add_pos b (mul_pos s.hv hp),
    add_pos c (mul_pos s.hv hq),add_pos d (mul_pos s.hu hq)⟩
  rw [show L = t • hom o from rfl,map_smul,smul_eq_mul,←div_lt_iff₀ po,one_div]
  unfold t; linarith [abs_nonneg (f.Q 3),abs_nonneg (f.P 3)]

variable {A B X Y E F G U L : H}
    {a b x y e f g u o : Space} {n : FormH}

def Step (a b x y e f g u o : Space) :=
  Rise (hom a) (hom b) (hom x) (hom y) (hom e) (hom f) (hom g) (hom u) (hom o)

lemma convertStep (p : Rise A B X Y E F G U L)
    (ha : Rep A a) (hb : Rep B b) (hx : Rep X x) (hy : Rep Y y)
    (he : Rep E e) (hf : Rep F f) (hg : Rep G g) (hu : Rep U u) (ho : Rep L o) :
    Step a b x y e f g u o := by
  have h := p.norm ha.1 hb.1 hx.1 hy.1 he.1 hf.1 hg.1 hu.1 ho.1
  rwa [ha.2,hb.2,hx.2,hy.2,he.2,hf.2,hg.2,hu.2,ho.2] at h

lemma Step.rot (p : Step a b x y e f g u o) : Step b x y a f g u e o := Rise.rot p
lemma Step.flip (p : Step a b x y e f g u o) : Step a y x b e u g f o := Rise.flip p
lemma Step.reverse (p : Step a b x y e f g u o) : Step b a y x f e u g o := p.rot.flip

structure Lifted (o a b c d x y z w a' b' c' d' x' y' z' w' : Space) : Prop where
  roof : Step a b c d a' b' c' d' o
  xy : Step a b y x a' b' y' x' o
  yz : Step b c z y b' c' z' y' o
  zw : Step c d w z c' d' w' z' o
  wx : Step d a x w d' a' x' w' o

lemma Lifted.turn2 {c d z w a' b' c' d' x' y' z' w' : Space}
    (t : Lifted o a b c d x y z w a' b' c' d' x' y' z' w') :
    Lifted o c d a b z w x y c' d' a' b' z' w' x' y' :=
  ⟨t.roof.rot.rot,t.zw,t.wx,t.xy,t.yz⟩

def stepAt (n : FormH) (L : H) (p : Space) := dropH (push n L (hom p))
lemma pushed (pl : 0 < L 3) (pn : 0 < n (hom a)) : 0 < push n L (hom a) 3 :=
  add_pos zero_lt_one (mul_pos pn pl)

lemma Rep.pushed (h : Rep X a) (n : FormH) (L : H)
    (pl : 0 < L 3) (pn : 0 < n X) : Rep (push n L X) (stepAt n L a) := by
  refine ⟨add_pos h.1 (mul_pos pn pl),?_⟩
  rw [h.eq,map_smul,drop_scale _ h.1]; rfl

lemma radial_step (q : D a b x y) (v : Rep L o)
    (na : 0 < n (hom a)) (nb : 0 < n (hom b)) (nx : 0 < n (hom x)) (ny : 0 < n (hom y)) :
    Step a b x y (stepAt n L a) (stepAt n L b) (stepAt n L x) (stepAt n L y) o :=
  convertStep (radial n q na nb nx ny) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)
    ⟨pushed v.1 na,rfl⟩ ⟨pushed v.1 nb,rfl⟩ ⟨pushed v.1 nx,rfl⟩ ⟨pushed v.1 ny,rfl⟩ v

lemma back {c d z w : Space} (p : Deck a b c d x y z w) (v : Rep L o)
    (na : 0 < n (hom a)) (nb : 0 < n (hom b)) (nc : 0 < n (hom c)) (nd : 0 < n (hom d))
    (nx : 0 < n (hom x)) (ny : 0 < n (hom y)) (nz : 0 < n (hom z)) (nw : 0 < n (hom w)) :
    Lifted o a b c d x y z w (stepAt n L a) (stepAt n L b) (stepAt n L c) (stepAt n L d)
      (stepAt n L x) (stepAt n L y) (stepAt n L z) (stepAt n L w) :=
  ⟨radial_step p.roof v na nb nc nd,radial_step p.xy v na nb ny nx,
    radial_step p.yz v nb nc nz ny,radial_step p.zw v nc nd nw nz,radial_step p.wx v nd na nx nw⟩
end
end HexMesh.Cone.Collar
