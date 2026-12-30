import Cone.Crown
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

variable {a b c d e f g h : Space}

lemma opposite (u : D a b f e) (v : D a d h e) :
    J e f h a = -J a b d e := by
  rw [cir e f h a,cir e h a f,jump u.flip v.flip,cir a e b d]

lemma viewed {m : FormH} (a0 : m (hom a)=0) (b0 : m (hom b)=0)
    (d0 : m (hom d)=0) (hx : 0 < m (hom x)) (ho : 0 < m (hom o)) :
    J a b d x = J a b d o := same_plane_sign a0 b0 d0 ho hx

lemma Setting.base (s : Setting p o Ω) :
    ∃ m : FormH, 0 < m (hom o) ∧ (∀ i : Shell.Id, 4 ≤ i → m (hom (p i))=0) ∧
      0 < m (hom (p 3)) := by
  obtain ⟨m,h⟩ := s.picture.lower.cap
  obtain ⟨k,v,z⟩ := s.low
  have nz := nzJ (s.picture.good.2.1 6)
  have w (i : Shell.Id) (j : 4 ≤ i) : m (hom (p i))=0 := by
    have u := height nz k (z 9 (by decide)) (z 8 (by decide)) (z 10 (by decide)) v.ne' (hom (p i))
    rw [z i j,zero_mul] at u
    have y := height nz m h.a0 h.b0 h.d0 h.pos.ne' (hom (p i))
    rw [(mul_eq_zero.mp u).resolve_left v.ne',mul_zero] at y
    exact (mul_eq_zero.mp y.symm).resolve_right nz
  have w' (i : Index) : m (hom (p (wi i)))=0 := w _ (by fin_cases i <;> decide)
  exact ⟨m,h.pos,w,lt_of_le_of_ne (h.nonneg _ (s.picture.points _))
    (fun y => black s.picture s.top h.pos w' 0 y.symm)⟩

lemma Setting.sign (s : Setting p o Ω) : J (p 7) (p 6) (p 4) o = -sense p o 0 := by
  obtain ⟨l,r,t⟩ := s.top
  obtain ⟨m,v,z,a⟩ := s.base
  have j : J (p 3) (p 2) (p 0) (p 7) = sense p o 0 :=
    nearer r (s.picture.good.2.1 0) t
  rw [viewed (z 7 (by decide)) (z 6 (by decide)) (z 4 (by decide)) v a,
    opposite s.picture.upper.xy s.picture.upper.wx.rev,j]

namespace Dial
variable (t : Dial p o n)
include t
lemma cell (i : Shell.Id) : Rep (push n (hom o) (hom (p i))) (moved p o n i) :=
  (Rep.unit _).pushed _ _ zero_lt_one (t.pos i)
lemma layer (u : Admissible p o) : Layer p (moved p o n) o :=
  fun i => radial_step (u.1 i) (Rep.unit _) (t.pos _) (t.pos _) (t.pos _) (t.pos _)
lemma step (s : Setting p o Ω) :
    Step (p 7) (p 6) (p 5) (p 4) (moved p o n 7) (moved p o n 6)
      (moved p o n 5) (moved p o n 4) o :=
  radial_step s.waist (Rep.unit _) (t.pos _) (t.pos _) (t.pos _) (t.pos _)
lemma travel (u : Admissible p o) (i j k r : Shell.Id) :
    J (moved p o n i) (moved p o n j) (moved p o n k) (moved p o n r) =
    J (p i) (p j) (p k) (p r) := by
  have z := pin n (show vol (hom (p 3)) (hom (p 2)) (hom (p 0)) (hom o) ≠ 0 from
    nzJ (u.2.1 0))
  have h := congrArg sgn (vol_linear (push n (hom o)) (hom (p i)) (hom (p j)) (hom (p k)) (hom (p r)))
  rw [(t.cell i).eq,(t.cell j).eq,(t.cell k).eq,(t.cell r).eq,
    vol_sgn _ _ _ _ (t.cell i).1 (t.cell j).1 (t.cell k).1 (t.cell r).1,
    sgn_mul,z,sgn_pos (add_pos zero_lt_one t.center),one_mul] at h
  exact h
end Dial
end
end HexMesh.Cone.Collar.Crown
