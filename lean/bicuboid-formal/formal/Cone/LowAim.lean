import Cone.LowFan
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive Set Filter Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {p : Positions} {o : Space} {Ω : Set Space}

open Sweep Sweep.Equator
namespace Motor
variable {f : Roof} (h : Motor p o f)


def lead := (1+h.g.q) • f.B - h.g.V • f.Y
def aim := h.lead - f.Y - f.Z
def target (e : ℝ) := hom (p 10) + e • h.aim

lemma aim_pos (low : Floor p o) (ad : Admissible p o) {n : FormH}
    (np : 0 < n (hom o)) (nn : ∀ i, 0 ≤ n (hom (p i))) (z : n (hom (p 10))=0) :
    0 < n h.aim := by
  obtain ⟨a,b,c⟩ := low.fan ad nn z
  have d : n (hom (p 5))=0 := D.zero (ad.1 5).rot.rot.rot z c a
  have u : n (hom (p 7))=0 := D.zero (ad.1 8).rot.rot.rot z b c
  have v : 0 < n (hom (p 2)) := by
    apply lt_of_le_of_ne (nn _)
    intro e
    have t : n (hom (p 1))=0 := D.zero (ad.1 4) c d e.symm
    have r : n (hom (p 3))=0 := D.zero (ad.1 1).rot.rot c u e.symm
    have s : n (hom (p 0))=0 := D.zero (ad.1 0).rot e.symm t r
    exact no_dark (f:=f) np (h.matched.a'.zero r) (h.matched.b'.zero e.symm)
      (h.matched.d'.zero s) (h.matched.x'.zero u)
  simp only [aim,lead,map_sub,map_smul,smul_eq_mul,h.matched.y'.zero c,h.matched.z'.zero d,
    mul_zero,sub_zero]
  exact mul_pos (add_pos zero_lt_one h.g.pq) (h.matched.b'.pos v)

lemma targets (low : Floor p o) (fr : Picture p o Ω) {a b c d : Space} {n : FormH}
    (s : Support Ω o a b c d n) : ∀ᶠ e in tiny, 0 < n (h.target e) := by
  have nn := fun i => s.nonneg _ (fr.points i)
  simp only [target,map_add,map_smul,smul_eq_mul]
  rcases (nn 10).eq_or_lt with z|v
  · simp only [←z,zero_add]
    filter_upwards [small_pos] with e he
    exact mul_pos he (h.aim_pos low fr.good s.pos nn z.symm)
  · exact small_linear v _

lemma level_pos (fr : Picture p o Ω) {H' : H} {n : FormH}
    (s : Support Ω o (p 3) (p 2) (p 1) (p 0) n) (a : 0 < n H') :
    0 < h.l H' := by
  have na := h.matched.a'.zero s.a0
  have nb := h.matched.b'.zero s.b0
  have nd := h.matched.d'.zero s.d0
  have nx : 0 < n f.X := by
    apply lt_of_le_of_ne (h.matched.x'.nn (s.nonneg _ (fr.points _)))
    intro u
    exact no_dark (f:=f) s.pos na nb nd u.symm
  obtain ⟨x,y,z,w,eq⟩ := expand4 f.nz H'
  rw [eq] at a ⊢
  simp only [map_add,map_smul,smul_eq_mul,na,nb,nd,h.level.a0,h.level.b0,h.level.d0,h.level.x1,
    mul_zero,zero_add,mul_one] at a ⊢
  exact pos_of_mul_pos_left a nx.le

lemma entrance (low : Floor p o) (fr : Picture p o Ω) :
    ∀ᶠ e in tiny, 0 < (h.target e) 3 ∧ 0 < h.n (h.target e) ∧ 0 < h.l (h.target e) ∧
      ∀ i, sense p (dropH (h.target e)) i = sense p o i := by
  obtain ⟨l,s⟩ := fr.upper.cap
  have vv : ∀ᶠ e in tiny, ∀ i, sense p (dropH (h.target e)) i = sense p o i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨n,t⟩ := fr.support i
    filter_upwards [small_linear zero_lt_one (h.aim 3),h.targets low fr t] with e hp hv
    have r : Rep (h.target e) (dropH (h.target e)) := ⟨hp,rfl⟩
    exact nearer t (fr.good.2.1 i) (r.from_pos hv)
  filter_upwards [small_linear zero_lt_one (h.aim 3),small_linear h.illum.nj (h.n h.aim),
    h.targets low fr s,vv] with e hp hn hl hv
  exact ⟨hp,by simpa only [target,map_add,map_smul,smul_eq_mul] using hn,h.level_pos fr s hl,hv⟩

end Motor
end
end HexMesh.Cone.Collar
