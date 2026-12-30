import Cone.FlapRoute
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}

open Params Ratios Adaptive.Double
variable {w : Face → Shape}


lemma front_half (ad : Admissible p x) (h : Ordered p x w) (r t : Shell.Id → Scale)
    (red : (eqn w true 8 9 .forward).Holds r)
    (blue : (eqn w false 8 9 .forward).Holds t)
    {L : H} {e : ℝ} (he : 0 < e)
    (rt : Route (leaf w r t 8).grid ((leaf w r t 8).front (leaf w r t 9) e) L skip3) :
    ∀ᶠ s in tiny, Realizes 163 (fun z => outer p x r t 8 z + outer p x r t 9 z -
      sense p x 8 * (leaf w r t 8).debit L s skip3 z) := by
  have nz (k : Face) : orient (w k).A (w k).B (w k).D (w k).O ≠ 0 := by
    rw [h.a,h.b,h.d,h.apex];exact nzJ (ad.2.1 k)
  have spin : sgn (orient (w 9).A (w 9).B (w 9).D (w 9).O) =
      -sgn (orient (w 8).A (w 8).B (w 8).D (w 8).O) := by
    simp only [h.a,h.b,h.d,h.apex]
    change sense p x 9 = -sense p x 8
    rw [ad.2.2 9,ad.2.2 8,show winding 9 = -winding 8 by decide,neg_mul]
  have u := (leaf w r t 8).port (leaf w r t 9) (nz 8) (nz 9)
    (by simp only [leaf,h.a];rfl) (by simp only [leaf,h.b];rfl) (by simp only [leaf,h.apex])
    rfl rfl red blue spin he rt
  filter_upwards [u] with s g
  apply g.pointwise
  intro z
  simp only [Sheet.boundary,leaf,h.a,h.b,h.c,h.d,h.apex,outer,sense,footprint,Shell.Adaptive.patch]

lemma refunds (h : Ordered p x w) (r t : Shell.Id → Scale)
    (L : H) (e : ℝ) (z : Test) :
    (leaf w r t 6).debit L e skip2 z = -(leaf w r t 8).debit L e skip3 z := by
  rw [Sheet.debit_second,Sheet.third]
  simp only [leaf,h.c,h.a,h.d,h.apex];rfl

lemma port_join (v : Vista p o Ω) (low : Same p 6 7)
    (g : Guides p n l m) (pn : 0 < n (hom x)) (pl : 0 < l (hom x)) (pm : 0 < m (hom x))
    (y : LitAt p Ω o x) (ad : Admissible p x) (h : Ordered p x w) (r t : Shell.Id → Scale)
    (r6 : (eqn w true 6 7 .direct).Holds r) (t6 : (eqn w false 6 7 .direct).Holds t)
    (r8 : (eqn w true 8 9 .forward).Holds r) (t8 : (eqn w false 8 9 .forward).Holds t) :
    Realizes 217 (fun z => (outer p x r t 6 z + outer p x r t 7 z) +
      (outer p x r t 8 z + outer p x r t 9 z)) := by
  obtain ⟨c,pc,sc,left⟩ := lower_route v low g pn pl y ad h r t
  obtain ⟨e,he,right⟩ := front_route v g pm y ad h r t pc sc
  have a := Double.half ad h r t 6 7 rfl rfl (by decide) low r6 t6 left
  have b := front_half ad h r t r8 t8 he right
  obtain ⟨s,u,j⟩ := (a.and b).exists
  apply (u.add j).pointwise
  intro z
  rw [refunds h r t,ad.2.2 6,ad.2.2 8,show winding 6=winding 8 by decide]
  ring
end
end HexMesh.Cone.Collar.Window
#print axioms HexMesh.Cone.Collar.Window.port_join
