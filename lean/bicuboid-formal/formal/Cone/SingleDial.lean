import Cone.ThreeRatios

/-! A single waist homology with independent signed adjustments to the caps.
The three scalar equalities are automatic. The open inequalities and the
planar collar are checked separately. -/
namespace HexMesh.Cone.Collar.Window
noncomputable section
open Shell Shell.Adaptive Set Filter Topology Sweep Sweep.Equator Redraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {p q : Positions} {o x : Space} {Ω : Set Space} {n l m : FormH} {L X : H}


structure Dial where
  H0 : Planes
  a : ℝ
  b : ℝ
  t : ℝ
  move : FormH
  pole : H
  na : a ≠ 0
  nb : b ≠ 0
  openPole : 0 < move pole

namespace Dial
variable (d : Dial)
def base (i : Face) : FormH :=
  if i = 0 then d.H0 0 + d.a⁻¹ • d.move else
  if i = 6 then d.H0 6 + d.b⁻¹ • d.move else d.H0 i
def output : Planes := fun i => carried d.move d.pole (d.base i)
def valAt (p : Positions) (i : Face) (k : Shell.Id) := testAt d.H0 p i k
def upper (p : Positions) (k : Shell.Id) :=
  d.t * (d.a * d.valAt p 0 k - d.b * d.valAt p 6 k)
def lower (p : Positions) (k : Shell.Id) :=
  d.upper p k - d.a * d.valAt p 0 k + d.b * d.valAt p 6 k

structure Rails (p q : Positions) : Prop where
  ny : d.valAt p 2 6 ≠ 0
  nz : d.valAt p 8 5 ≠ 0
  atX : d.move (hom (p 7)) =
    d.upper p 6 * d.valAt p 2 7 / d.valAt p 2 6 - d.a * d.valAt p 0 7
  atY : d.move (hom (p 6)) = d.upper p 6 - d.a * d.valAt p 0 6
  atZ : d.move (hom (p 5)) = d.upper p 5 - d.a * d.valAt p 0 5
  atW : d.move (hom (p 4)) =
    d.lower p 5 * d.valAt p 8 4 / d.valAt p 8 5 - d.b * d.valAt p 6 4
  ray : ∀ k : Shell.Id, 4 ≤ k → k < 8 → Rep (push d.move d.pole (hom (p k))) (q k)

lemma pull (r : d.Rails p q) {i j : Face} {k l : Shell.Id}
    (ka : 4 ≤ k) (kb : k < 8) (la : 4 ≤ l) (lb : l < 8)
    (w : testAt d.base p i k * testAt d.base p j l =
         testAt d.base p i l * testAt d.base p j k) :
    testAt d.output q i k * testAt d.output q j l =
      testAt d.output q i l * testAt d.output q j k := by
  have x := r.ray k ka kb
  have y := r.ray l la lb
  simp only [testAt,transfer d.openPole (d.base i) x,transfer d.openPole (d.base j) x,
    transfer d.openPole (d.base i) y,transfer d.openPole (d.base j) y] at w
  rw [mul_mul_mul_comm,mul_mul_mul_comm (push d.move d.pole (hom (p l)) 3),
    mul_comm (push d.move d.pole (hom (p l)) 3)] at w
  exact mul_left_cancel₀ (mul_pos x.1 y.1).ne' w

lemma triple (r : d.Rails p q) : Matched q d.output := by
  have ha := d.na
  have hb := d.nb
  have base0 (j) : testAt d.base p 0 j =
      d.valAt p 0 j + d.a⁻¹*d.move (hom (p j)) := by
    simp [testAt,base,valAt]
  have base6 (j) : testAt d.base p 6 j =
      d.valAt p 6 j + d.b⁻¹*d.move (hom (p j)) := by
    simp [testAt,base,valAt]
  have up2 (j) : testAt d.base p 2 j = d.valAt p 2 j := rfl
  have up8 (j) : testAt d.base p 8 j = d.valAt p 8 j := rfl
  constructor
  · apply d.pull r (by decide) (by decide) (by decide) (by decide)
    rw [base0,base0,up2,up2,r.atX,r.atY]
    have hy := r.ny
    field_simp
    ring
  · apply d.pull r (by decide) (by decide) (by decide) (by decide)
    rw [base0,base0,base6,base6,r.atY,r.atZ]
    unfold upper
    field_simp
    ring
  · apply d.pull r (by decide) (by decide) (by decide) (by decide)
    rw [base6,base6,up8,up8,r.atZ,r.atW]
    have hz := r.nz
    unfold lower
    field_simp
    ring

theorem single (a : Admissible p o) (s : Layer p q o) (r : d.Rails p q)
    (v : Measured q o d.output) : Realizes 494 (outside p o) :=
  s.combine a (measured_join (s.inside a) v (d.triple r))
end Dial
end
end HexMesh.Cone.Collar.Window
#print axioms HexMesh.Cone.Collar.Window.Dial.single

