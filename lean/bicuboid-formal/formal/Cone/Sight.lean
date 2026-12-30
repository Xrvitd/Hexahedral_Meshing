import Cone.RimChart
namespace HexMesh.Cone.Collar.Redraw
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep
set_option maxHeartbeats 2300000
set_option maxRecDepth 3800

variable {a b c d e f g h L C : H}

lemma same_plane_sign {n : FormH} (na : n a=0) (nb : n b=0) (nd : n d=0)
    (hl : 0 < n L) (hc : 0 < n C) : sgn (vol a b d C)=sgn (vol a b d L) := by
  have eq : n L * vol a b d C = n C * vol a b d L := by
    by_cases t : vol a b d L = 0
    · by_cases v : vol a b d C = 0
      · rw [t,v,mul_zero,mul_zero]
      exact (height v n na nb nd hc.ne' L).symm
    exact height t n na nb nd hl.ne' C
  have u := congrArg sgn eq
  rwa [sgn_mul,sgn_mul (n C),sgn_pos hc,sgn_pos hl,one_mul,one_mul] at u

/-- The new center stays on the far side of the new face, while the first
corner of the previous face is on its near side. -/
lemma ascend (q : Diag a b c d) (r : Diag e f g h)
    (u : Diag a b f e) (v : Diag b c g f) (w : Diag c d h g) (z : Diag d a e h)
    {n m : FormH} (na : n a=0) (nb : n b=0) (nd : n d=0)
    (me : m e=0) (mf : m f=0) (mh : m h=0)
    (ne : 0 < n e) (nc : 0 < n C) (ma : m a < 0) (mc : 0 < m C) : Rise a b c d e f g h C := by
  have old := same_plane_sign na nb nd nc ne
  refine ⟨q,r,u,v,w,z,old,?_⟩
  have p : 0 < m (-a) := by rw [map_neg];exact neg_pos.mpr ma
  have s := same_plane_sign me mf mh p mc
  have k : sgn (vol e f h a) = -sgn (vol a b d e) := by
    rw [cycle e f h a,cycle e h a f,u.flip.travel z.rot, cycle a e b d]
  have rev : vol e f h (-a) = -vol e f h a := map_neg (plane e f h) a
  rw [s,rev,sgn_minus,k,_root_.neg_neg,old]

lemma rep_support {n : FormH} {x y z u o : Space} {Ω : Set Space}
    (r : Rep a x) (s : Rep b y) (t : Rep c z) (v : Rep d u) (m : Rep C o)
    (pa : n a=0) (pb : n b=0) (pc : n c=0) (pd : n d=0)
    (po : 0 < n C) (q : ∀ x ∈ Ω, 0 ≤ n (hom x)) : Support Ω o x y z u n := by
  have g {X : H} {p : Space} (h : Rep X p) (u : n X=0) : n (hom p)=0 := by
    rw [h.eq,map_smul,smul_eq_mul] at u
    exact (mul_eq_zero.mp u).resolve_left h.1.ne'
  exact ⟨m.from_pos po,g r pa,g s pb,g t pc,g v pd,q⟩

lemma fall_nn {n : FormH} {x : Space} (r : Rep a x) (p : 0 ≤ n a) : 0 ≤ n (hom x) := by
  rw [r.eq,map_smul,smul_eq_mul] at p
  exact nonneg_of_mul_nonneg_right p r.1

lemma same_origin {p : Positions} {o x : Space} {Ω : Set Space} (f : Picture p o Ω)
    (h : ∀ i : Face, ∃ n, Support Ω o (p (face i).a) (p (face i).b) (p (face i).c)
      (p (face i).d) n ∧ 0 < n (hom x)) :
    Admissible p x ∧ outside p x = outside p o := by
  have w : sense p x = sense p o := by
    funext i
    obtain ⟨_,s,v⟩ := h i
    exact nearer s (f.good.2.1 i) v
  unfold Admissible outside
  rw [w]
  exact ⟨f.good,rfl⟩
end
end HexMesh.Cone.Collar.Redraw
