import Cone.LowAim
namespace HexMesh.Cone.Collar
noncomputable section
open Shell Shell.Adaptive Set Filter Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
variable {p : Positions} {o : Space} {Ω : Set Space}

open Sweep Sweep.Equator
namespace Motor
variable {f : Roof} (h : Motor p o f)


lemma enter_center {u L : H} (a : Rep u o) (b : Rep L o) {n : FormH} (t : 0 < n u) :
    Rep (push n L u) o := by
  have eq : push n L u = (u 3 + n u * L 3) • hom o := by
    rw [pushing,add_smul,mul_smul,←b.eq,←a.eq]
  rw [eq]
  exact (Rep.unit _).copy (add_pos a.1 (mul_pos t b.1))

lemma passage (L : H) : push h.n L h.lead = h.g.F L := by
  rw [h.g.second,pushing,lead,map_sub,map_smul,map_smul,h.illum.nb,h.illum.ny,
    smul_eq_mul,smul_eq_mul]
  congr 2
  ring

lemma outlet {e : ℝ} (he : 0 < e) (x : Rep (h.target e) o) (L : H)
    (z : Vault f h.g o h.l L) : OpenRay (h.move L) o := by
  have a : Clear (h.g.MY L) (h.g.MZ L) (h.g.F L) (push h.n L (hom (p 10)))
      (push h.n L (h.target e)) := by
    have y : push h.n L f.Y = h.g.MY L := by rw [pushing,h.illum.ny];rfl
    have w : push h.n L f.Z = h.g.MZ L := by rw [pushing,h.illum.nz];rfl
    refine ⟨e,e,e,1,he,he.le,he,zero_le_one,?_⟩
    rw [target,aim,map_add,map_smul,map_sub,map_sub,h.passage,y,w,one_smul]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  obtain ⟨_,py,pz,_⟩ := h.waist z
  have pb : Rep (h.g.F L) (h.move L 2) := ⟨z.b,rfl⟩
  have pj : Rep (push h.n L (hom (p 10))) (h.move L 10) :=
    (Rep.unit _).pushed h.n L z.orig.1 h.illum.nj
  exact a.reframe py pz pb pj (enter_center x z.orig (x.pos h.illum.no))
    (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)

theorem open_center (low : Floor p o) (fr : Picture p o Ω) :
    ∃ u, ∃ k : Motor p u f, k.g = h.g ∧ Admissible p u ∧ outside p u = outside p o ∧
      ∃ L, Vault f k.g u k.l L ∧ OpenRay (k.move L) u := by
  obtain ⟨e,pe,pt,pn,pl,v⟩ := (small_pos.and (h.entrance low fr)).exists
  let u := dropH (h.target e)
  have r : Rep (h.target e) u := ⟨pt,rfl⟩
  have ad : Admissible p u := by
    have w : sense p u = sense p o := funext v
    unfold Admissible
    rw [w]
    exact fr.good
  have eq : outside p u = outside p o := by
    have w : sense p u = sense p o := funext v
    unfold outside
    rw [w]
  let k : Motor p u f := ⟨h.g,h.n,h.l,h.matched,h.level,r.from_pos pl,
    ⟨h.illum.na,h.illum.nb,h.illum.nc,h.illum.nd,h.illum.np,h.illum.nq,
      r.from_pos pn,h.illum.ni,h.illum.nj,h.illum.nk,h.illum.nr⟩⟩
  obtain ⟨L,z⟩ := k.enough
  exact ⟨u,k,rfl,ad,eq,L,z,k.outlet pe r L z⟩

#print axioms open_center
end Motor
end
end HexMesh.Cone.Collar
