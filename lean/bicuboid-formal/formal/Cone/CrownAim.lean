import Cone.CrownMove
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}


def SideView (p : Positions) (o : Space) (n : FormH) (i : Index) (l : FormH) :=
  l (hom (moved p o n (wi i)))=0 ∧ l (hom (moved p o n (wi (i+1))))=0 ∧
  l (hom (p (wi i)))=0 ∧ 0 < l (hom (p (wi (i+3)))) ∧ 0 < l (hom (p 10))

def LidView (p : Positions) (o : Space) (n : FormH) (l : FormH) :=
  l (hom (moved p o n 7))=0 ∧ l (hom (moved p o n 6))=0 ∧
  l (hom (moved p o n 4))=0 ∧ 0 < l (hom (p 7)) ∧ 0 < l (hom (p 10))

structure Inside (p : Positions) (o : Space) (n : FormH) (x : Space) : Prop where
  lid : ∃ l, LidView p o n l ∧ 0 < l (hom x)
  side : ∀ i, ∃ l, SideView p o n i l ∧ 0 < l (hom x)
  floor : ∃ m : FormH, (∀ i : Shell.Id, 4 ≤ i → m (hom (p i))=0) ∧
    0 < m (hom o) ∧ 0 < m (hom x)
  ray : OpenRay (rest p o n) x

namespace Dial
variable (t : Dial p o n)
include t
lemma zeroAt {l : FormH} (i : Shell.Id)
    (e : l (push n (hom o) (hom (p i)))=0) : l (hom (moved p o n i))=0 := by
  rw [(t.cell i).eq,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (t.cell i).1.ne'

lemma lid (s : Setting p o Ω) : ∃ l, LidView p o n l := by
  obtain ⟨m,v,z⟩ := s.low
  let l := m (hom o) • n - (1+n (hom o)) • m
  have a (i : Shell.Id) (j : 4 ≤ i) : l (hom (moved p o n i))=0 := by
    apply t.zeroAt
    simp only [l,LinearMap.sub_apply,LinearMap.smul_apply,pushing,map_add,map_smul,
      smul_eq_mul,z i j]
    ring
  have b (i : Shell.Id) (j : 4 ≤ i) : 0 < l (hom (p i)) := by
    simpa only [l,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,z i j,mul_zero,sub_zero]
      using mul_pos v (t.pos i)
  exact ⟨l,a _ (by decide),a _ (by decide),a _ (by decide),b _ (by decide),b _ (by decide)⟩

lemma side (s : Setting p o Ω) (i : Index) : ∃ l, SideView p o n i l := by
  obtain ⟨m,v,z⟩ := s.low
  obtain ⟨f,g⟩ := (upper_wall s.picture i).2
  let l := m (hom o) • f - f (hom o) • m
  have w (j : Index) : m (hom (p (wi j)))=0 := z _ (by fin_cases j <;> decide)
  have y (j : Index) (k : f (hom (p (wi j)))=0) : l (hom (moved p o n (wi j)))=0 := by
    apply t.zeroAt
    simp only [l,LinearMap.sub_apply,LinearMap.smul_apply,pushing,map_add,map_smul,smul_eq_mul,
      k,w]
    ring
  have h := bright s.picture s.top s.waist i g (i+3)
    ((by decide : ∀ i : Index, i+3 ≠ i) i) ((by decide : ∀ i : Index, i+3 ≠ i+1) i)
  have u : 0 < f (hom (p 10)) :=
    interior_light s.picture s.low (fun j => g.nonneg _ (s.picture.points j)) _ h 1
  refine ⟨l,y i g.d0,y _ g.c0,?_,?_,?_⟩
  · simp [l,w,g.d0]
  · simpa only [l,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,w,mul_zero,sub_zero]
      using mul_pos v h
  · simpa only [l,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,z 10 (by decide),
      mul_zero,sub_zero] using mul_pos v u

theorem inside (s : Setting p o Ω) : ∃ x, Inside p o n x := by
  obtain ⟨m,v,z⟩ := s.low
  obtain ⟨l,b⟩ := t.lid s
  choose f h using t.side s
  let A := hom (moved p o n 6) - hom (p 6) - hom (p 5)
  let X (e : ℝ) := hom (p 10) + e • A
  have live {k : FormH} (y : 0 < k (hom (p 10))) : ∀ᶠ e in tiny, 0 < k (X e) := by
    simp only [X,map_add,map_smul,smul_eq_mul]
    exact small_linear y _
  have all : ∀ᶠ e in tiny, ∀ i, 0 < f i (X e) :=
    eventually_all.mpr fun i => live (h i).2.2.2.2
  have ok : ∀ᶠ e in tiny, 0 < X e 3 := small_linear (show 0 < hom (p 10) 3 from zero_lt_one) (A 3)
  obtain ⟨e,pe,px,a,d⟩ := (small_pos.and (ok.and ((live b.2.2.2.2).and all))).exists
  have r : Rep (X e) (dropH (X e)) := ⟨px,rfl⟩
  have y : 0 < m (hom (moved p o n 6)) := by
    apply (t.cell 6).from_pos
    simp only [pushing,map_add,map_smul,smul_eq_mul,z 6 (by decide),zero_add]
    exact mul_pos (t.pos _) v
  have mz : 0 < m (X e) := by
    simp only [X,A,map_add,map_smul,map_sub,z 5 (by decide),z 6 (by decide),z 10 (by decide),
      smul_eq_mul,sub_zero,zero_add]
    exact mul_pos pe y
  refine ⟨_,⟨l,b,r.from_pos a⟩,fun i => ⟨f i,h i,r.from_pos (d i)⟩,⟨m,z,v,r.from_pos mz⟩,?_⟩
  have q : Clear (hom (p 6)) (hom (p 5)) (hom (moved p o n 6)) (hom (p 10)) (X e) := by
    refine ⟨e,e,e,1,pe,pe.le,pe,zero_le_one,?_⟩
    simp only [X,A,one_smul,neg_smul,smul_sub]
    abel
  exact q.reframe (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) r
    (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _) (Rep.unit _)
end Dial
end
end HexMesh.Cone.Collar.Crown
