import Cone.CrownJoin
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

namespace Dial
variable (t : Dial p o n)
include t

lemma axis : Same (rest p o n) 2 3 := by
  have k (i) : Strut (p i) (moved p o n i) (-(hom o)) := by
    let r := n (hom (p i))
    have a : 0 < r⁻¹ := inv_pos.mpr (t.pos i)
    refine ⟨r⁻¹,r⁻¹ * _ ,a,mul_pos a (t.cell i).1,?_⟩
    rw [←smul_smul,←(t.cell i).eq,pushing,smul_add,smul_smul,inv_mul_cancel₀ (t.pos i).ne',one_smul]
    abel
  exact (long₁ _).mpr ((k 4).alike (k 5) (k 7))

omit t in
lemma wall_eq (i j : H) (L : H) (n : FormH) :
    n j • push n L i + n i • j = n i • push n L j + n j • i := by
  rw [pushing,pushing,smul_add,smul_add,smul_comm (n i) (n j) L]
  abel

lemma top : Same (rest p o n) 0 1 := by
  obtain ⟨a,b,c,d,v,eq,tune⟩ := t.head
  have movedEq := congrArg (push n (hom o)) eq
  simp only [map_add,map_smul] at movedEq
  apply topSame
  exact equalize (t.cell 7) (t.cell 6) (t.cell 5) (t.cell 4) (Rep.unit (p 6)) (Rep.unit (p 7))
    v (t.pos 6) tune movedEq (wall_eq (hom (p 7)) (hom (p 6)) (hom o) n)

lemma middle : Same (rest p o n) 4 5 := by
  obtain ⟨c,d,eq⟩ := t.waist
  have z : n (hom (p 5)) • hom (p 6) + n (hom (p 6)) • push n (hom o) (hom (p 5)) =
      n (hom (p 6)) • hom (p 5) + n (hom (p 5)) • push n (hom o) (hom (p 6)) := by
    rw [add_comm,add_comm (n (hom (p 6)) • hom (p 5))]
    exact wall_eq _ _ _ _
  have q := equalize (Rep.unit (p 6)) (Rep.unit (p 5)) (t.cell 5) (t.cell 6)
    (Rep.unit (p 9)) (Rep.unit (p 10)) (t.pos 5) (t.pos 5) (mul_comm _ (n (hom (p 6)))) z eq
  obtain ⟨r,i,j,k,l,a,b⟩ := q
  exact ⟨r,⟨i,j,a⟩,⟨k,l,b⟩⟩

theorem fill (s : Setting p o Ω) (w : Rising p ∨ Same p 6 7) :
    ∃ k ≤ 490, Realizes k (outside p o) := by
  obtain ⟨x,u⟩ := t.inside s
  have r : Rising (rest p o n) ∨ Same (rest p o n) 6 7 := by
    cases w with
    | inl z => exact .inl z
    | inr z => exact .inr z
  obtain ⟨k,h,a⟩ := thread_cases (u.admissible s t).1 t.top t.middle u.ray t.axis r
  refine ⟨6+k,by omega,?_⟩
  apply ((u.six s t).add a).pointwise
  intro z
  ring

end Dial
#print axioms Dial.fill
end
end HexMesh.Cone.Collar.Crown
