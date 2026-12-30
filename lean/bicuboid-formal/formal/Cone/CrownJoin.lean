import Cone.CrownSides
namespace HexMesh.Cone.Collar.Crown
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {p : Positions} {o x : Space} {Ω : Set Space} {n : FormH}

open Layer

theorem Inside.six (u : Inside p o n x) (s : Setting p o Ω) (t : Dial p o n) :
    Realizes 6 (fun e => outside p o e - outside (rest p o n) x e) := by
  let q := rest p o n
  let y := moved p o n
  have ad := s.picture.good
  have h := (t.layer ad).one ad
  have a : Admissible y o := (t.layer ad).inside ad
  have z : D (y 7) (y 6) (y 5) (y 4) := (t.step s).high
  obtain ⟨l,r,b⟩ := s.top
  have m : J (y 3) (y 2) (y 0) (y 7) = sense p o 0 :=
    (t.travel ad 3 2 0 7).trans (nearer r (ad.2.1 0) b)
  have d0 : D (y 3) (y 2) (y 1) (y 0) := a.1 0
  have d1 : D (y 3) (y 2) (y 6) (y 7) := a.1 1
  have d2 : D (y 1) (y 0) (y 4) (y 5) := (a.1 2).rot.rot.flip
  have d3 : D (y 0) (y 3) (y 7) (y 4) := (a.1 3).rot
  have d4 : D (y 2) (y 1) (y 5) (y 6) := (a.1 4).rot.rot.rot.flip
  have c := wrap d0 z d1 d4 d2 d3 (m.symm ▸ ad.2.1 0)
  apply (((((h 0).add (h 1)).add ((h 2).add (h 3))).add (h 4)).add c).pointwise
  intro e
  have w : sense q x = sense p o := (u.admissible s t).2
  have eq := (u.admissible s t).1.1
  have t2 : e.quad (y 1) (y 0) (y 4) (y 5) = -footprint y e 2 :=
    ((a.1 2).rot.rot.flipQ e).trans (by rw [(a.1 2).rot.rotQ,(a.1 2).rotQ];rfl)
  have t3 : e.quad (y 0) (y 3) (y 7) (y 4) = footprint y e 3 := (a.1 3).rotQ e
  have t4 : e.quad (y 2) (y 1) (y 5) (y 6) = -footprint y e 4 :=
    ((a.1 4).rot.rot.rot.flipQ e).trans (by rw [(a.1 4).rot.rot.rotQ,(a.1 4).rot.rotQ,(a.1 4).rotQ];rfl)
  have q0 : e.quad (y 7) (y 6) (y 5) (y 4) = footprint q e 0 := rfl
  have q1 : strip p y e 6 7 = footprint q e 1 :=
    ((eq 1).rot.rotQ e).trans ((eq 1).rotQ e)
  have q2 : strip p y e 4 5 = -footprint q e 2 := (eq 2).flipQ e
  have q3 : strip p y e 4 7 = -footprint q e 3 := (eq 3).flipQ e
  have q4 : strip p y e 6 5 = footprint q e 4 := rfl
  have a0 : e.quad (y 3) (y 2) (y 1) (y 0) = footprint y e 0 := rfl
  have a1 : e.quad (y 3) (y 2) (y 6) (y 7) = footprint y e 1 := rfl
  change _ = outside p o e - outside q x e
  unfold walls piece outside
  rw [m,a0,a1,t2,t3,t4,q0,ring_sum,ring_sum,w]
  have low (i : Face) (b : 5 ≤ i) : footprint q e i = footprint p e i := by
    fin_cases i <;> first | rfl | (exfalso;exact (by decide : ¬_) b)
  rw [low 5 (by decide),low 6 (by decide),low 7 (by decide),low 8 (by decide),low 9 (by decide)]
  rw [show sense p o = fun i => winding i * sense p o 0 from funext ad.2.2]
  simp only [around,face,winding]
  rw [q1,q2,q3,q4]
  ring
end
end HexMesh.Cone.Collar.Crown
